#!/bin/bash
# p3_job.sh NAME ID,ID,... : one job of workflow p3-engine.  For each TILE box of data/p3/tiles_A.txt: engine | hk6vchk (pass A) and engine | chk2 (pass B) run in
# parallel (regeneration, nothing stored); rows go to out/p3/NAME/rows.tsv with one atomic append per box:
#   id  tokens  wallA  hash  X  wallB  nodesB  hashB      (a box above LIMIT tokens is split in z1 like the local lanes: parent row has B fields "-", children carry both passes)
# Any bad cell (X != 0), checker rejection, hash or count mismatch writes out/p3/NAME/ANOMALY and stops with exit 3.  A box is not started when the remaining budget is too short
# (id goes to deferred.txt, exit 0).  SEG_MIN: after this many minutes no new box is started (file `paused` written, exit 0); the workflow runs the script again in the next step, after saving rows.tsv to actions/cache.  Boxes already in rows.tsv are skipped (rerun of a job continues).  Env: BUDGET_MIN (default 280), LIMIT (5000000).
set -u
NAME=$1; BOXES=${2//,/ }
ROOT=$(cd "$(dirname "$0")/../.." && pwd); BIN=$ROOT/rust/p3/target/release; DATA=$ROOT/data/p3; L=$DATA/l5_ext.txt
OUT=$ROOT/out/p3/$NAME; W=$OUT/w; mkdir -p $W; ROWS=$OUT/rows.tsv; : > $OUT/deferred.txt; touch $ROWS; rm -f $OUT/paused
LIMIT=${LIMIT:-5000000}; T0=${JOB_T0:-$(date +%s)}; DEADLINE=$((T0 + ${BUDGET_MIN:-280} * 60))
SEG_END=$(( $(date +%s) + ${SEG_MIN:-100000} * 60 ))   # segment: no new box is started after this; rerun of the script (next step) continues from rows.tsv
POL="THB=0.5 THG=0.5 FRULE=new TN=1 M2V=0.0625 M2S=32 M1=1 M1X=1 MF=1 YFIRST=0.125 MAXWORK=1000000000"
{ date -u; uname -a; nproc; rustc --version; sha256sum $BIN/hk6v $BIN/hk6vchk $BIN/chk2 $L; echo "LIMIT=$LIMIT BUDGET_MIN=${BUDGET_MIN:-280} boxes: $BOXES"; } > $OUT/env.txt 2>&1
field() { tr ' ' '\n' < "$1" | awk -F= -v k="$2" '$1==k{print $2; exit}'; }
anomaly() { echo "$(date -u +%T) ANOMALY $*" | tee -a $OUT/ANOMALY; echo "::error::p3 job $NAME anomaly: $*"; exit 3; }
have() { awk -F'\t' -v i="$1" '$1==i{f=1} END{exit !f}' $ROWS; }
rowf() { awk -F'\t' -v i="$1" -v c="$2" '$1==i{print $c; exit}' $ROWS; }
RATE=$(awk -F'\t' '$2>0{a=$3; if($6!="-" && $6>a)a=$6; x=a/$2; if(x>m)m=x} END{if(m>0)print m}' $ROWS)   # observed seconds per token (max of the two passes), from earlier rows
pass_a() { env $POL Z1LO=$2 Z1HI=$3 Z2LO=$4 Z2HI=$5 C0=$4 ROOT3= $BIN/hk6v $L 2>/dev/null | env FRULE=new $BIN/hk6vchk $L > $W/$1.a; echo $? > $W/$1.arc; }
pass_b() { env $POL Z1LO=$2 Z1HI=$3 Z2LO=$4 Z2HI=$5 C0=$4 ROOT3= $BIN/hk6v $L 2>/dev/null | env FRULE=new $BIN/chk2 $L > $W/$1.b; echo $? > $W/$1.brc; }
runbox() { # id z1lo z1hi z2lo z2hi weight depth
  local id=$1 z1l=$2 z1h=$3 z2l=$4 z2h=$5 w=$6 tok toka ta tb ha hb nb xa xb nowt rc
  if have $id; then # resumed row: recurse into children if it was a split parent
    tok=$(rowf $id 2); if [ "$(rowf $id 6)" = "-" ] && [ "$tok" -gt $LIMIT ]; then split_children $id $z1l $z1h $z2l $z2h $w; fi; return; fi
  nowt=$(date +%s)
  if [ $nowt -gt $SEG_END ]; then touch $OUT/paused; return; fi
  if [ -n "$RATE" ] && [ $(awk -v n=$nowt -v d=$DEADLINE -v r=$RATE -v w=$w 'BEGIN{print (n + 1.5*r*w > d)}') = 1 ]; then echo "$id" >> $OUT/deferred.txt; return; fi
  rm -f $W/$id.*; local sa=$(date +%s)
  pass_a $id $z1l $z1h $z2l $z2h & local pa=$!
  pass_b $id $z1l $z1h $z2l $z2h & local pb=$!
  wait $pa; local ea=$(date +%s)
  grep -q "^HK6MCHK ACCEPT-COMPLETE" $W/$id.a 2>/dev/null || { kill $pb 2>/dev/null; anomaly "checker A rejection or failure, box $id rc=$(cat $W/$id.arc) : $(head -c 300 $W/$id.a)"; }
  xa=$(field $W/$id.a X); [ "$xa" = 0 ] || { kill $pb 2>/dev/null; anomaly "BAD CELL box $id X=$xa (pass A)"; }
  toka=$(tr ' ' '\n' < $W/$id.a | awk -F= '/^(S|U|G|E|C|R|P|Q|F|B|M|N|V|T)=/{s+=$2} END{print s}'); ha=$(field $W/$id.a hash); ta=$((ea - sa))
  if [ "$toka" -gt $LIMIT ] && [ ${#id} -lt 8 ]; then # split like the local lanes: A-only parent row, B discarded
    kill $pb 2>/dev/null; wait $pb 2>/dev/null
    printf "%s\t%s\t%s\t%s\t%s\t-\t-\t-\n" $id $toka $ta $ha $xa >> $ROWS; echo "$(date -u +%T) SPLIT $id tokens=$toka"
    split_children $id $z1l $z1h $z2l $z2h $w; return; fi
  wait $pb; local eb=$(date +%s)
  grep -q "^CHK2 ACCEPT-COMPLETE" $W/$id.b 2>/dev/null || anomaly "checker chk2 rejection or failure, box $id rc=$(cat $W/$id.brc) : $(head -c 300 $W/$id.b)"
  xb=$(field $W/$id.b X); [ "$xb" = 0 ] || anomaly "BAD CELL box $id X=$xb (pass B)"
  hb=$(field $W/$id.b hash); nb=$(field $W/$id.b nodes); tb=$((eb - sa))
  [ "$ha" = "$hb" ] && [ "$toka" = "$nb" ] || anomaly "HASH/COUNT MISMATCH box $id A=$ha/$toka B=$hb/$nb"
  printf "%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n" $id $toka $ta $ha $xa $tb $nb $hb >> $ROWS
  RATE=$(awk -v r="${RATE:-0}" -v a=$ta -v b=$tb -v t=$toka 'BEGIN{x=(a>b?a:b)/t; print (x>r?x:r)}')
  echo "$(date -u +%T) box $id tokens=$toka hash=$ha A=${ta}s B=${tb}s ok"; rm -f $W/$id.*; }
split_children() { local id=$1 w=$6 c; shift; python3 -I $ROOT/scripts/ci/p3_split.py $id "$@" | head -2 > $W/$id.kids
  while read cid a b c2 d; do runbox $cid $a $b $c2 $d $(awk -v w=$w 'BEGIN{print w/2}'); done < $W/$id.kids; }
for id in $BOXES; do
  co=$(awk -v i=$id '$1==i{print $2,$3,$4,$5,$6}' $DATA/tiles_A.txt); [ -n "$co" ] || anomaly "unknown box $id"
  set -- $co; est=$5; runbox $id $1 $2 $3 $4 $((est * 2))
done
[ -e $OUT/paused ] && echo "segment paused (more boxes pending)" | tee $OUT/summary.txt || echo "job $NAME finished: $(wc -l < $ROWS) rows, $(wc -l < $OUT/deferred.txt) deferred, $(( $(date +%s) - T0 )) s" | tee $OUT/summary.txt
exit 0
