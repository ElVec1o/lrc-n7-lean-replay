#!/bin/bash
# st7r_job.sh ITEM WORKERS NEG : timed pilot of the St7R Lean replay for ONE leaf item (reader of RH_DICT: renonce + witness dictionary + tokdef + linters off).
#   ITEM    = 16-hex item id of data/st7r_pilot/it_<ITEM>/  (certificate piece of the St7R tree, closed leaf item, kind-0 witnesses only)
#   WORKERS = lean processes at once for the module build (par_build.py)
#   NEG     = 1: negative control (the root chunk's token list is truncated; the build must FAIL with a kernel 'decide' failure, nothing else)
# Pipeline (all steps timed into out/st7r/<ITEM>/stages.tsv):
#   conv0  wconv2 nowrite=1     -> PARMAX (one Par per dictionary scope)
#   conv   wconv2 dict=...      -> .qchunk files (maxnodes 100 per chunk) + dictionary entries
#   eval   lean DictEval.lean   -> FT table of every dictionary entry (verified reader, compiled #eval)
#   mkdict rhtools              -> RHDict/D_<tag>.lean
#   mkmod  rhtools              -> RHE/E_<tag>_k.lean (40 chunks per module, tokdef, linter.all false)
#   build  par_build.py         -> kernel check of the dictionary module and of every chunk module (decide +kernel)
#   axioms                      -> #print axioms of DICT_chk and item_good; only propext / Classical.choice / Quot.sound allowed
# Nothing generated is stored in git.  The item theorem is  item_good : CascOKOn hdrSt7R [0..6] -> Good PAR (GoalW hdrSt7R) T0 : the cascade facts hC stay a HYPOTHESIS in this pilot.
set -eo pipefail
ID="$1"; WORKERS="${2:-1}"; NEG="${3:-0}"; T="${ID:0:8}"
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"; cd "$ROOT"
O="out/st7r/$ID"; rm -rf "$O"; mkdir -p "$O/it/items" "$O/it/pieces" out/logs RHDict RHE
SRC="data/st7r_pilot/it_$ID"; [ -d "$SRC" ] || { echo "unknown item $ID"; exit 1; }
cp data/st7r_pilot/hdr.txt "$O/it/hdr.txt"; cp "$SRC"/items/* "$O/it/items/"; cp "$SRC"/pieces/* "$O/it/pieces/"; cp "$SRC"/done.log "$SRC"/queue.log "$SRC"/seed.done "$O/it/"
W="rust/wconv2/target/release/wconv2"; R="rust/wconv2/target/release/rhtools"
OUT=.lake/build/lib/lean; LP="$(lake env printenv LEAN_PATH)"; LEAN="$(lake env which lean)"
case "$(uname)" in Darwin) TV='-l' ;; *) TV='-v' ;; esac
STG="$O/stages.tsv"; printf 'stage\twall_s\tuser_s\tsys_s\tmaxrss_kb\n' > "$STG"
stage() {   # stage NAME cmd... : run with /usr/bin/time, append a row (stdout of cmd is passed through)
  local n="$1"; shift; local t0; t0=$(date +%s.%N)
  ${TIMEBIN:-/usr/bin/time} -f '%U %S %M' -o "$O/t.$n" "$@"
  local t1; t1=$(date +%s.%N)
  awk -v n="$n" -v w="$(awk -v a="$t1" -v b="$t0" 'BEGIN{print a-b}')" 'NR==1{printf "%s\t%.2f\t%s\t%s\t%s\n", n, w, $1, $2, $3}' "$O/t.$n" >> "$STG"
}
echo "item $ID tag $T workers $WORKERS neg $NEG host $(uname -m) $(lscpu | grep -i 'model name' | head -1 | sed 's/.*: *//') nproc $(nproc) load $(cut -d' ' -f1-3 /proc/loadavg)"
J0=$(date +%s)
# 1. parmax pass, 2. conversion with dictionary
stage conv0 bash -c "$W $O/it $O/nowrite pieces=$ID maxnodes=100 nowrite=1 renonce=1 2>&1 | grep '^PARMAX' > $O/parmax.txt"
PAR=$(sed 's/PARMAX \[//; s/\]//; s/ //g' "$O/parmax.txt"); echo "PAR=$PAR"; [ -n "$PAR" ]
stage conv bash -c "$W $O/it $O/x pieces=$ID maxnodes=100 renonce=1 audit=1 par=$PAR dict=$O/d > $O/conv.log 2>&1"
grep -E '^(chunks|nodes|PARMAX|AUDIT|DICT|round-trip)' "$O/conv.log" | cut -c1-200
grep -q ' errors 0 ' "$O/conv.log" || { tail -5 "$O/conv.log"; echo "CONVERTER ERRORS"; exit 1; }
grep -q 'shared 0' "$O/conv.log" || { echo "AUDIT: shared low64 words"; exit 1; }
# 3. dictionary entry evaluation (verified reader, compiled #eval)
"$R" evalmk "$O/d"
stage eval bash -c "LEAN_PATH=$PWD/$OUT:$LP $LEAN $O/d/DictEval.lean > $O/d/FT.txt 2> $O/d/FT.err < /dev/null"
[ -s "$O/d/FT.txt" ] && ! grep -q FAIL "$O/d/FT.txt" || { head -5 "$O/d/FT.err" "$O/d/FT.txt"; echo "DICT EVAL FAILED"; exit 1; }
# 4. dictionary module, 5. chunk modules
"$R" mkdict "$O/d" "D_$T" 1 32 | tail -1
cp "$O/d/D_$T.lean" "RHDict/D_$T.lean"
DICTDIR="$O/d" SPLIT=40 TOKDEF=1 LINT0=1 "$R" mkmod "E_$T" "D_$T" "RHE/E_$T.lean" "$O"/x/*.qchunk | tee "$O/mkmod.txt"
MODS=$(sed 's/.*modules //' "$O/mkmod.txt" | tr ',' ' '); LAST=$(echo $MODS | tr ' ' '\n' | tail -1)
# check module: axioms of the dictionary check and of the item theorem
cat > "RHE/X_$T.lean" <<LEAN
import Mathlib
import RHDict.D_$T
import RHE.$LAST
#check @RHE.$LAST.item_good
#print axioms RHDict.D_$T.DICT_chk
#print axioms RHE.$LAST.item_good
LEAN
if [ "$NEG" = 1 ]; then   # truncate the token list of the root chunk (last module, last tokdef line) to its first 12 tokens
  python3 -I - "RHE/$LAST.lean" <<'PY'
import sys, re
p = sys.argv[1]; L = open(p).read().split('\n')
idx = max(i for i, l in enumerate(L) if l.startswith('tokdef toks'))
m = re.match(r'(tokdef \S+ ")([^"]*)(")$', L[idx]); toks = m.group(2).split(' ')
L[idx] = m.group(1) + ' '.join(toks[:12]) + m.group(3); open(p, 'w').write('\n'.join(L)); print('NEG: root token list', len(toks), '->', 12)
PY
fi
{ echo "RHDict.D_$T"; for m in $MODS; do echo "RHE.$m"; done; echo "RHE.X_$T"; } > "$O/modules.list"
echo "modules: $(wc -l < "$O/modules.list"), generated source $(du -sk RHDict/D_$T.lean RHE/E_${T}_*.lean | awk '{s+=$1} END{print s}') KB"
if [ -n "$DRY" ]; then echo DRY; exit 0; fi
# 6. kernel check of everything
B0=$(date +%s.%N); set +e
python3 -I scripts/ci/par_build.py "$O/modules.list" "st7r-$ID" "$WORKERS" > "$O/build.log" 2>&1; RC=$?
set -e; B1=$(date +%s.%N)
if [ "$NEG" = 1 ]; then
  [ "$RC" != 0 ] || { echo "NEGATIVE CONTROL: the build SUCCEEDED (it must fail)"; exit 1; }
  grep -E 'BUILD FAIL' "$O/build.log" | head -2
  if grep -qiE "unknown (constant|identifier)|unknown namespace|unexpected token|expected '" "$O/build.log"; then echo "NEGATIVE CONTROL FAILED FOR THE WRONG REASON"; tail -30 "$O/build.log"; exit 1; fi
  grep -qiE "decide|failed to reduce|evaluate to .false|is not a theorem|type mismatch" "$O/build.log" || { echo "NEGATIVE CONTROL: no kernel/decide failure message"; tail -30 "$O/build.log"; exit 1; }
  grep -iE "decide|failed|mismatch" "$O/build.log" | head -3 | cut -c1-240
  echo "ST7R NEG $ID OK (build failed with a kernel/decide failure)"; exit 0
fi
[ "$RC" = 0 ] || { tail -40 "$O/build.log"; echo "BUILD FAILED"; exit 1; }
printf 'build\t%.2f\t0\t0\t0\n' "$(awk -v a="$B1" -v b="$B0" 'BEGIN{print a-b}')" >> "$STG"
grep -E 'BUILD PASS' "$O/build.log"
# 7. forbidden constructs and axioms
if grep -lE 'sorry|native_decide|ofReduceBool' "RHDict/D_$T.lean" RHE/E_${T}_*.lean "RHE/X_$T.lean"; then echo "FORBIDDEN CONSTRUCT in generated source"; exit 1; fi
if grep -lE "declaration uses 'sorry'|unknown constant|unknown identifier|error:" out/logs/RHDict.D_$T.log out/logs/RHE.E_${T}_*.log out/logs/RHE.X_$T.log; then echo "ERROR/SORRY in a module log"; exit 1; fi
grep -h "depends on axioms" "out/logs/RHE.X_$T.log" | tee "$O/axioms.txt"
[ "$(wc -l < "$O/axioms.txt")" = 2 ] || { cat "out/logs/RHE.X_$T.log"; echo "axiom lines missing"; exit 1; }
! grep -Eq "sorryAx|ofReduceBool|trustCompiler" "$O/axioms.txt" || { echo "AXIOM CHECK FAILED"; exit 1; }
python3 -I - "$O/axioms.txt" <<'PY'
import sys, re
ok = {'propext', 'Classical.choice', 'Quot.sound'}
for l in open(sys.argv[1]):
    m = re.search(r'\[(.*)\]', l); s = set(x.strip() for x in m.group(1).split(',')) if m else set()
    assert s <= ok, ('non-standard axiom', l)
print('axioms standard only')
PY
# 8. result row
J1=$(date +%s)
sumt() { shift; awk 'BEGIN{FS=": "} /User time \(seconds\)/{u+=$2} /System time \(seconds\)/{s+=$2} /Maximum resident/{if($2>m)m=$2} END{printf "%.2f %.2f %d", u, s, m}' "$@"; }
read DU DS DM <<< "$(sumt x out/time-RHDict.D_$T.txt)"
read EU ES EM <<< "$(sumt x $(ls out/time-RHE.E_${T}_*.txt))"
read XU XS XM <<< "$(sumt x out/time-RHE.X_$T.txt)"
prof() { cat $2 | grep -E "^(\s*)$1" | awk '{v=$NF; if(v ~ /ms$/){sub("ms","",v)} else if(v ~ /s$/){sub("s","",v); v=v*1000}; s+=v} END{printf "%d", s}'; }
EL=$(cat out/logs/RHE.E_${T}_*.log | grep took | grep elaboration | awk '{v=$NF; if(v ~ /ms$/){sub("ms","",v)} else if(v ~ /s$/){sub("s","",v); v=v*1000}; s+=v} END{printf "%d", s}')
KE=$(cat out/logs/RHE.E_${T}_*.log | grep took | grep 'type checking' | awk '{v=$NF; if(v ~ /ms$/){sub("ms","",v)} else if(v ~ /s$/){sub("s","",v); v=v*1000}; s+=v} END{printf "%d", s}')
NODES=$(sed -n 's/.*nodes \([0-9]*\) root.*/\1/p' "$O/mkmod.txt" | head -1); CH=$(sed -n 's/^chunks \([0-9]*\) .*/\1/p' "$O/mkmod.txt" | head -1); TK=$(sed -n 's/^chunks [0-9]* tokens \([0-9]*\) .*/\1/p' "$O/mkmod.txt")
ENT=$(sed -n 's/^DICT entries \([0-9]*\) .*/\1/p' "$O/conv.log"); RE=$(sed -n 's/^DICT .* reuse \([0-9.]*\)$/\1/p' "$O/conv.log")
NM=$(echo $MODS | wc -w)
add() { awk -v a="$*" 'BEGIN{n=split(a,x," "); s=0; for(i=1;i<=n;i++) s+=x[i]; printf "%.2f", s}'; }
st() { awk -F'\t' -v s="$1" -v c="$2" '$1==s{print $c}' "$STG"; }
printf 'item\tnodes\tchunks\ttokens\tentries\treuse\tmodules\tworkers\tconv_s\teval_user_sys_s\tdict_user_sys_s\tchunkmods_user_sys_s\tcheck_user_sys_s\telab_ms\tkernel_ms\tbuild_wall_s\tjob_wall_s\tmaxrss_mb\n' > "$O/result.tsv"
printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$ID" "$NODES" "$CH" "$TK" "$ENT" "$RE" "$NM" "$WORKERS" \
  "$(add $(st conv0 3) $(st conv0 4) $(st conv 3) $(st conv 4))" "$(add $(st eval 3) $(st eval 4))" "$(add $DU $DS)" "$(add $EU $ES)" "$(add $XU $XS)" \
  "$EL" "$KE" "$(st build 2)" "$((J1 - J0))" "$(( (DM > EM ? DM : EM) / 1024 ))" >> "$O/result.tsv"
cat "$O/result.tsv"
echo "ST7R ITEM $ID PASS"
