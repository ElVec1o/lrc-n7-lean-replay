#!/bin/bash
# st7r_job_rk2.sh ITEM WORKERS NEG : CHUNK_COST variant of st7r_job_rk.sh: kind-2 witnesses through a small verified dictionary (WLeafRK1 chunk_closedRK2, converter dictk2=1), ExtAll projections by ONE lemma (no theorem per external cell).
# (original header follows)  SPLIT_FAST test of the MIXED reader (WLeafRK0 chunk_closedRK) on a SLICE of a split item (maxtotal nodes; the rest become stub holes = external hypotheses ExtAll).
# Kind-0 nodes: inline witness with extension digits and the dominance leaf (flag 6, converter rd=1); kind-2 nodes: inline witness read by the verified kind-2 reader, flag-0 certificate leaf; NO dictionary.
# Derived from st7r_job_k2.sh.  Env knobs: MAXTOTAL (default 20000), MAXN (chunk nodes, 100), SPLITN (chunks per module, 40), CONVX (extra converter args), CELL, DRY=1 (stop after the statement hashes).
# Gates: converter errors 0; audit `shared 0`; item_good axioms EXACTLY propext, Classical.choice, Quot.sound; no sorry/native_decide; NEG: the build must fail only in the last chunk module at a `by decide +kernel` line.
set -eo pipefail
ID="$1"; WORKERS="${2:-3}"; NEG="${3:-0}"; T="${ID:0:8}"; SPLITN="${SPLITN:-40}"; CELL="${CELL:-rk}"; MAXN="${MAXN:-100}"; MAXTOTAL="${MAXTOTAL:-20000}"; CONVX="${CONVX:-}"
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"; cd "$ROOT"
O="out/st7r/$ID"; rm -rf "$O"; mkdir -p "$O/it/items" "$O/it/pieces" out/logs RHE RHDict
SRC="data/st7r_pilot/it_$ID"; [ -d "$SRC" ] || { echo "unknown item $ID"; exit 1; }
if [ -f "$SRC/hdr_own.txt" ]; then cp "$SRC/hdr_own.txt" "$O/it/hdr.txt"; else cp data/st7r_pilot/hdr.txt "$O/it/hdr.txt"; fi
cp "$SRC"/items/* "$O/it/items/"; cp "$SRC"/pieces/* "$O/it/pieces/"; for pp in "$O"/it/pieces/*.bin.part0; do [ -e "$pp" ] || continue; b="${pp%.part0}"; cat "$b".part* > "$b"; rm -f "$b".part*; done; cp "$SRC"/done.log "$SRC"/queue.log "$SRC"/seed.done "$O/it/"
W="rust/wconv2k/target/release/wconv2"; R="rust/wconv2k/target/release/rhtools"
OUT=.lake/build/lib/lean; LP="$(lake env printenv LEAN_PATH)"; LEAN="$(lake env which lean)"
STG="$O/stages.tsv"; printf 'stage\twall_s\tuser_s\tsys_s\tmaxrss_kb\n' > "$STG"
stage() { local n="$1"; shift; local t0; t0=$(date +%s.%N); /usr/bin/time -f '%U %S %M' -o "$O/t.$n" "$@"; local t1; t1=$(date +%s.%N)
  awk -v n="$n" -v w="$(awk -v a="$t1" -v b="$t0" 'BEGIN{print a-b}')" 'NR==1{printf "%s\t%.2f\t%s\t%s\t%s\n", n, w, $1, $2, $3}' "$O/t.$n" >> "$STG"; }
echo "cell $CELL item $ID tag $T workers $WORKERS neg $NEG maxtotal $MAXTOTAL maxn $MAXN splitn $SPLITN convx [$CONVX] host $(uname -m) $(lscpu | grep -i 'model name' | head -1 | sed 's/.*: *//') nproc $(nproc) load $(cut -d' ' -f1-3 /proc/loadavg)"
J0=$(date +%s)
stage conv bash -c "$W $O/it $O/x pieces=$ID maxnodes=$MAXN renonce=1 audit=1 fused=1 maxtotal=$MAXTOTAL rd=1 dict=$O/d dictk2=1 $CONVX > $O/conv.log 2>$O/conv.err; rc=\$?; grep -h -i -E 'FUSED|salt|plan' $O/conv.err >> $O/conv.log; exit \$rc"
grep -E '^(chunks|nodes|PARMAX|AUDIT|round-trip|K2|FUSED|close1)|salt-misses' "$O/conv.log" | cut -c1-240
grep -q ' errors 0 ' "$O/conv.log" || { tail -5 "$O/conv.log"; echo "CONVERTER ERRORS"; exit 1; }
grep -E 'AUDIT' "$O/conv.log" | grep -o 'shared [0-9]*' | head -1 > "$O/audit_shared.txt"; cat "$O/audit_shared.txt"
grep -q 'shared 0' "$O/conv.log" || { echo "AUDIT: shared low64 words"; exit 1; }
if [ -s "$O/d/entries.txt" ]; then
  "$R" evalmk "$O/d"
  stage eval bash -c "LEAN_PATH=$PWD/$OUT:$LP $LEAN $O/d/DictEval.lean > $O/d/FT.txt 2> $O/d/FT.err < /dev/null"
  [ -s "$O/d/FT.txt" ] && ! grep -q FAIL "$O/d/FT.txt" || { head -5 "$O/d/FT.err" "$O/d/FT.txt"; echo "DICT EVAL FAILED"; exit 1; }
else : > "$O/d/entries.txt"; : > "$O/d/FT.txt"; echo "no kind-2 witness: empty dictionary"; fi
"$R" mkdict "$O/d" "D_$T" 1 32 | tail -1
cp "$O/d/D_$T.lean" "RHDict/D_$T.lean"
SPLIT=$SPLITN TOKDEF=1 LINT0=1 "$R" mkmod "E_$T" "RK2:P_$T:D_$T" "RHE/E_$T.lean" "$O"/x/*.qchunk | tee "$O/mkmod.txt"
cp RHE/E_$T.ledger.tsv RHE/E_$T.cells.tsv "$O/" 2>/dev/null || true
MODS=$(sed 's/.*modules //' "$O/mkmod.txt" | tr ',' ' ')
LAST=$(grep -l '^theorem item_good' RHE/E_${T}_*.lean | sed 's#RHE/##; s#\.lean##' | head -1); [ -n "$LAST" ] || { echo "no item_good module"; exit 1; }
PFILE="RHE/P_$T.lean"; [ -f "$PFILE" ] || { echo "no Par module"; exit 1; }
cat > "RHE/X_$T.lean" <<LEAN
import Mathlib
import RHE.P_$T
import RHDict.D_$T
import RHE.$LAST
#check @RHE.$LAST.item_good
#print axioms RHDict.D_$T.DICT_chk
#print axioms RHE.$LAST.item_good
LEAN
python3 -I - "$T" "$O" "$PFILE" <<'PY2'
import re, glob, hashlib, sys
T, O = sys.argv[1], sys.argv[2]
dec, tok, nstmt = [], [], 0
for f in sorted(glob.glob('RHE/E_%s_*.lean' % T) + glob.glob('RHE/E_%sX.lean' % T)):
    for l in open(f, encoding='utf-8'):
        l = l.rstrip('\n')
        if l.startswith(('theorem good_', 'theorem item_good', 'noncomputable def T0_', 'noncomputable def EXT_', 'def ExtAll', 'theorem ext_')): dec.append(l)
        elif l.startswith('tokdef toks'): tok.append(l)
dec.sort(); tok.sort()
open(O + '/decl.txt', 'w').write('\n'.join(dec) + '\n')
h = lambda L: hashlib.sha256('\n'.join(L).encode()).hexdigest()[:16]
dd = hashlib.sha256(open(sys.argv[3], 'rb').read()).hexdigest()[:16]
open(O + '/hashes.txt', 'w').write('stmt16 %s\ntok16 %s\ndict16 %s\ndecls %d\ntokdefs %d\n' % (h(dec), h(tok), dd, len(dec), len(tok)))
print('hashes', open(O + '/hashes.txt').read().replace('\n', ' '))
PY2
# statement gate modulo the Par-dependent literals (old path vs new path): decode T0_/EXT_ literals in lanes of W bits (W = first Par number)
python3 -I scripts/ci/st7r_stmt_gate_rk.py hashpar "$O/decl.txt" "$PFILE" > "$O/gate_rk.txt" || { echo "gate script failed"; exit 1; }
cat "$O/gate_rk.txt"
{ echo "RHE.P_$T"; echo "RHDict.D_$T"; for m in $MODS; do echo "RHE.$m"; done; echo "RHE.X_$T"; } > "$O/modules.list"
echo "modules: $(wc -l < "$O/modules.list"), generated source $(du -sk RHE/E_${T}*.lean | awk '{s+=$1} END{print s}') KB"
if [ -n "$DRY" ]; then echo "DRY: stopped after the statement hashes"; cat "$O/hashes.txt"; echo "ST7R RK ITEM $ID cell $CELL DRY OK"; exit 0; fi
if [ "$NEG" = 1 ]; then
  python3 -I - "RHE/$LAST.lean" <<'PY'
import sys, re
p = sys.argv[1]; L = open(p).read().split('\n')
idx = max(i for i, l in enumerate(L) if l.startswith('tokdef toks'))
m = re.match(r'(tokdef \S+ ")([^"]*)(")$', L[idx]); toks = m.group(2).split(' ')
L[idx] = m.group(1) + ' '.join(toks[:12]) + m.group(3); open(p, 'w').write('\n'.join(L)); print('NEG: root token list', len(toks), '->', 12)
PY
fi
B0=$(date +%s.%N); set +e
python3 -I scripts/ci/par_build_st7r.py "$O/modules.list" "st7r-$ID" "$WORKERS" > "$O/build.log" 2>&1; RC=$?
set -e; B1=$(date +%s.%N)
if [ "$NEG" = 1 ]; then
  [ "$RC" != 0 ] || { echo "NEGATIVE CONTROL: the build SUCCEEDED (it must fail)"; exit 1; }
  grep -E '^BUILD FAIL' "$O/build.log" | head -2
  grep -qE "^BUILD FAIL RHE\.$LAST rc" "$O/build.log" || { echo "NEG: the failing module is not $LAST"; tail -20 "$O/build.log"; exit 1; }
  LG="out/logs/RHE.$LAST.log"
  grep -E "^RHE/[A-Za-z0-9_]+\.lean:[0-9]+:[0-9]+: error:" "$LG" > "$O/neg_errors.txt" || { echo "NEG: no error line in $LG"; tail -20 "$LG"; exit 1; }
  ! grep -vE "^RHE/$LAST\.lean:" "$O/neg_errors.txt" || { echo "NEG: error lines outside $LAST"; exit 1; }
  ! grep -qiE "unknown|unexpected|expected|import|deterministic timeout|out of memory|elaboration function" "$O/neg_errors.txt" || { echo "NEG FOR THE WRONG REASON"; cat "$O/neg_errors.txt"; exit 1; }
  LN=$(head -1 "$O/neg_errors.txt" | cut -d: -f2); sed -n "${LN}p" "RHE/$LAST.lean" | grep -q 'by decide +kernel' || { echo "NEG: error line $LN is not a by-decide-kernel line"; sed -n "${LN}p" "RHE/$LAST.lean" | cut -c1-200; exit 1; }
  head -1 "$O/neg_errors.txt" | cut -c1-200
  echo "ST7R RK NEG $ID OK (build failed in $LAST at line $LN, a 'by decide +kernel' line, no other error kind)"; exit 0
fi
[ "$RC" = 0 ] || { tail -40 "$O/build.log"; echo "BUILD FAILED"; exit 1; }
printf 'build\t%.2f\t0\t0\t0\n' "$(awk -v a="$B1" -v b="$B0" 'BEGIN{print a-b}')" >> "$STG"
grep -E 'BUILD PASS' "$O/build.log"
if grep -lE 'sorry|native_decide|ofReduceBool' RHDict/D_$T.lean RHE/P_$T.lean RHE/E_${T}*.lean "RHE/X_$T.lean"; then echo "FORBIDDEN CONSTRUCT in generated source"; exit 1; fi
if grep -lE "declaration uses 'sorry'|unknown constant|unknown identifier|error:" out/logs/RHDict.D_$T.log out/logs/RHE.P_$T.log out/logs/RHE.E_${T}*.log out/logs/RHE.X_$T.log; then echo "ERROR/SORRY in a module log"; exit 1; fi
grep -h "depends on axioms" "out/logs/RHE.X_$T.log" | tee "$O/axioms_all.txt"
tail -1 "$O/axioms_all.txt" > "$O/axioms.txt"; head -1 "$O/axioms_all.txt" > "$O/axioms_dict.txt"
[ "$(wc -l < "$O/axioms_all.txt")" = 2 ] || { cat "out/logs/RHE.X_$T.log"; echo "axiom line missing"; exit 1; }
python3 -I - "$O/axioms.txt" <<'PY'
import sys, re
L = open(sys.argv[1]).read().strip().split('\n'); assert len(L) == 1
d = lambda l: set(x.strip() for x in re.search(r'\[(.*)\]', l).group(1).split(','))
ok = {'propext', 'Classical.choice', 'Quot.sound'}
assert d(L[0]) == ok, ('item_good axioms are not EXACTLY propext/Classical.choice/Quot.sound', L[0])
print('axioms: item_good EXACTLY propext, Classical.choice, Quot.sound')
PY
python3 -I - "$O/axioms_dict.txt" <<'PYD'
import sys, re
L = open(sys.argv[1]).read().strip().split('\n'); assert len(L) == 1
d = set(x.strip() for x in re.search(r'\[(.*)\]', L[0]).group(1).split(',') if x.strip())
assert d <= {'propext', 'Classical.choice', 'Quot.sound'}, ('DICT_chk axioms not standard', L[0])
print('axioms: DICT_chk', sorted(d))
PYD
J1=$(date +%s)
NODES=$(grep -E '^nodes ' "$O/conv.log" | head -1 | sed 's/nodes \([0-9]*\).*/\1/'); [ -n "$NODES" ] || NODES=$(sed -n 's/.*nodes \([0-9]*\) root.*/\1/p' "$O/mkmod.txt" | head -1)
B=$(awk -F'\t' '$1=="build"{print $2}' "$O/stages.tsv"); C=$(awk -F'\t' '$1=="conv"{print $2}' "$O/stages.tsv")
KT=$(cat out/logs/RHE.E_${T}*.log out/logs/RHDict.D_$T.log | grep "type checking" | awk '{v=$NF; if(v ~ /ms$/){sub("ms","",v)} else if(v ~ /s$/){sub("s","",v); v=v*1000}; s+=v} END{printf "%d", s}')
{ printf 'cell\titem\tnodes\tmodules\tworkers\tsplitn\tconv_s\tbuild_s\tkernel_ms\tjob_wall_s\tms_per_node_job\tms_per_node_build\tstmt16\ttok16\tdecls\tshared\n'
  printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$CELL" "$ID" "$NODES" "$(wc -l < "$O/modules.list")" "$WORKERS" "$SPLITN" "$C" "$B" "$KT" "$((J1 - J0))" \
    "$(awk -v w=$((J1-J0)) -v n="$NODES" 'BEGIN{printf "%.2f", w*1000/n}')" "$(awk -v w="$B" -v n="$NODES" 'BEGIN{printf "%.2f", w*1000/n}')" "$(awk '$1=="stmt16"{print $2}' "$O/hashes.txt")" "$(awk '$1=="tok16"{print $2}' "$O/hashes.txt")" "$(awk '$1=="decls"{print $2}' "$O/hashes.txt")" "$(cut -d' ' -f2 "$O/audit_shared.txt")"; } > "$O/result.tsv"
cat "$O/result.tsv"; echo "ST7R RK ITEM $ID cell $CELL PASS"
