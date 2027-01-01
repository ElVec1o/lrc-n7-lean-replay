#!/bin/bash
# st7r_job_k2.sh ITEM WORKERS NEG : D3 CI test of the kind-2 converter (rust/wconv2k, D3 salt fix) on a SLICE of a split item (maxtotal nodes; the rest become stub holes = external hypotheses ExtAll).
# Derived from st7r_job2.sh (dict reader, fused conversion).  Env knobs: MAXTOTAL (default 20000), MAXN (chunk nodes, 100), SPLITN (chunks per module, 40), CONVX (extra converter args, e.g. saltold=1 for the OLD scan),
#   ALLOWSHARED=1 (control only: do not stop on audit 'shared N>0'), DRY=1 (stop after the statement hashes), CELL.
# Gates: converter errors 0; audit `shared 0` (unless ALLOWSHARED); item_good axioms EXACTLY propext, Classical.choice, Quot.sound; no sorry/native_decide; NEG: the build must fail only in the last chunk module at a `by decide +kernel` line.
set -eo pipefail
ID="$1"; WORKERS="${2:-3}"; NEG="${3:-0}"; T="${ID:0:8}"; SPLITN="${SPLITN:-40}"; CELL="${CELL:-x}"; MAXN="${MAXN:-100}"; MAXTOTAL="${MAXTOTAL:-20000}"; CONVX="${CONVX:-}"; ALLOWSHARED="${ALLOWSHARED:-0}"
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"; cd "$ROOT"
O="out/st7r/$ID"; rm -rf "$O"; mkdir -p "$O/it/items" "$O/it/pieces" out/logs RHDict RHE
SRC="data/st7r_pilot/it_$ID"; [ -d "$SRC" ] || { echo "unknown item $ID"; exit 1; }
if [ -f "$SRC/hdr_own.txt" ]; then cp "$SRC/hdr_own.txt" "$O/it/hdr.txt"; else cp data/st7r_pilot/hdr.txt "$O/it/hdr.txt"; fi
cp "$SRC"/items/* "$O/it/items/"; cp "$SRC"/pieces/* "$O/it/pieces/"; cp "$SRC"/done.log "$SRC"/queue.log "$SRC"/seed.done "$O/it/"
W="rust/wconv2k/target/release/wconv2"; R="rust/wconv2k/target/release/rhtools"
OUT=.lake/build/lib/lean; LP="$(lake env printenv LEAN_PATH)"; LEAN="$(lake env which lean)"
STG="$O/stages.tsv"; printf 'stage\twall_s\tuser_s\tsys_s\tmaxrss_kb\n' > "$STG"
stage() { local n="$1"; shift; local t0; t0=$(date +%s.%N); /usr/bin/time -f '%U %S %M' -o "$O/t.$n" "$@"; local t1; t1=$(date +%s.%N)
  awk -v n="$n" -v w="$(awk -v a="$t1" -v b="$t0" 'BEGIN{print a-b}')" 'NR==1{printf "%s\t%.2f\t%s\t%s\t%s\n", n, w, $1, $2, $3}' "$O/t.$n" >> "$STG"; }
echo "cell $CELL item $ID tag $T workers $WORKERS neg $NEG maxtotal $MAXTOTAL maxn $MAXN splitn $SPLITN convx [$CONVX] allowshared $ALLOWSHARED host $(uname -m) $(lscpu | grep -i 'model name' | head -1 | sed 's/.*: *//') nproc $(nproc) load $(cut -d' ' -f1-3 /proc/loadavg)"
J0=$(date +%s)
stage conv bash -c "$W $O/it $O/x pieces=$ID maxnodes=$MAXN renonce=1 audit=1 fused=1 maxtotal=$MAXTOTAL dict=$O/d $CONVX > $O/conv.log 2>$O/conv.err; rc=\$?; grep -h -i -E 'FUSED|salt|plan' $O/conv.err >> $O/conv.log; exit \$rc"
grep -E '^(chunks|nodes|PARMAX|AUDIT|DICT|round-trip|K2|FUSED)|salt-misses' "$O/conv.log" | cut -c1-240
grep -q ' errors 0 ' "$O/conv.log" || { tail -5 "$O/conv.log"; echo "CONVERTER ERRORS"; exit 1; }
grep -E 'AUDIT' "$O/conv.log" | grep -o 'shared [0-9]*' | head -1 > "$O/audit_shared.txt"; cat "$O/audit_shared.txt"
if [ "$ALLOWSHARED" != 1 ]; then grep -q 'shared 0' "$O/conv.log" || { echo "AUDIT: shared low64 words"; exit 1; }; fi
if [ "${XONLY:-0}" = 1 ]; then   # test of the external-hypotheses module alone (no dictionary): PAR taken from the converter's PARFIX
  PARV=$(grep -h 'PARFIX' "$O/conv.log" | head -1 | sed 's/.*PARFIX \[\([0-9, ]*\)\].*/\1/; s/,/ /g'); echo "XONLY PAR: $PARV"; [ -n "$PARV" ]
  mkdir -p "$O/d"; DICTDIR="$O/d" SPLIT=$SPLITN TOKDEF=1 LINT0=1 "$R" mkmod "E_$T" "D_$T" "RHE/E_$T.lean" "$O"/x/*.qchunk | tee "$O/mkmod.txt" | cut -c1-200
  python3 -I - "RHE/E_${T}X.lean" "D_$T" "$PARV" "$O/XT.lean" <<'PYX'
import sys
src, dm, par, out = sys.argv[1:5]; t = open(src, encoding='utf-8').read()
t = t.replace('import RHDict.%s\n' % dm, '').replace(' RHDict.%s' % dm, '')
t = t.replace('\nopen Delta5', '\nopen Delta5', 1)
i = t.index('\nopen Delta5'); j = t.index('\n', i + 1)
t = t[:j + 1] + 'def PAR : Par := mkPar %s\n' % par + t[j + 1:]
t = t.replace('set_option maxRecDepth 100000', 'set_option maxRecDepth 100000\\nset_option profiler true\\nset_option profiler.threshold 3000', 1)
open(out, 'w', encoding='utf-8').write(t)
PYX
  stage xcheck bash -c "LEAN_PATH=$PWD/$OUT:$LP $LEAN $O/XT.lean > $O/XT.out 2>&1; echo rc=\$? >> $O/XT.out"
  head -c 3000 "$O/XT.out"; tail -1 "$O/XT.out" | grep -q 'rc=0' && ! grep -q 'error' "$O/XT.out" || { echo "XONLY FAILED"; exit 1; }
  echo "ST7R K2 XONLY $ID cell $CELL OK ($(grep -c '^theorem ext_' "$O/XT.lean") ext theorems, $(cat "$O/stages.tsv" | awk '$1=="xcheck"{print $2}') s)"; exit 0
fi
"$R" evalmk "$O/d"
stage eval bash -c "LEAN_PATH=$PWD/$OUT:$LP $LEAN $O/d/DictEval.lean > $O/d/FT.txt 2> $O/d/FT.err < /dev/null"
[ -s "$O/d/FT.txt" ] && ! grep -q FAIL "$O/d/FT.txt" || { head -5 "$O/d/FT.err" "$O/d/FT.txt"; echo "DICT EVAL FAILED"; exit 1; }
"$R" mkdict "$O/d" "D_$T" 1 32 | tail -1
cp "$O/d/D_$T.lean" "RHDict/D_$T.lean"
DICTDIR="$O/d" SPLIT=$SPLITN TOKDEF=1 LINT0=1 "$R" mkmod "E_$T" "D_$T" "RHE/E_$T.lean" "$O"/x/*.qchunk | tee "$O/mkmod.txt"
cp RHE/E_$T.ledger.tsv RHE/E_$T.cells.tsv "$O/" 2>/dev/null || true
MODS=$(sed 's/.*modules //' "$O/mkmod.txt" | tr ',' ' ')
LAST=$(grep -l '^theorem item_good' RHE/E_${T}_*.lean | sed 's#RHE/##; s#\.lean##' | head -1); [ -n "$LAST" ] || { echo "no item_good module"; exit 1; }
DMOD="RHDict.D_$T"; DFILE="RHDict/D_$T.lean"
cat > "RHE/X_$T.lean" <<LEAN
import Mathlib
import $DMOD
import RHE.$LAST
#check @RHE.$LAST.item_good
#print axioms RHDict.D_$T.DICT_chk
#print axioms RHE.$LAST.item_good
LEAN
python3 -I - "$T" "$O" "$DFILE" <<'PY2'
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
{ echo "$DMOD"; for m in $MODS; do echo "RHE.$m"; done; echo "RHE.X_$T"; } > "$O/modules.list"
echo "modules: $(wc -l < "$O/modules.list"), generated source $(du -sk $DFILE RHE/E_${T}*.lean | awk '{s+=$1} END{print s}') KB"
if [ -n "$DRY" ]; then echo "DRY: stopped after the statement hashes"; cat "$O/hashes.txt"; echo "ST7R K2 ITEM $ID cell $CELL DRY OK"; exit 0; fi
if [ "$NEG" = 1 ]; then
  python3 -I - "RHE/$LAST.lean" <<'PY'
import sys, re
p = sys.argv[1]; L = open(p).read().split('\n')
idx = max(i for i, l in enumerate(L) if l.startswith('tokdef toks'))
m = re.match(r'(tokdef \S+ ")([^"]*)(")$', L[idx]); toks = m.group(2).split(' ')
L[idx] = m.group(1) + ' '.join(toks[:12]) + m.group(3); open(p, 'w').write('\n'.join(L)); print('NEG: root token list', len(toks), '->', 12)
PY
fi
B0=$(date +%s.%N); HEAD_S=$(awk -v a="$B0" -v b="$J0" 'BEGIN{printf "%.1f", a-b}'); set +e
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
  echo "ST7R K2 NEG $ID OK (build failed in $LAST at line $LN, a 'by decide +kernel' line, no other error kind)"; exit 0
fi
[ "$RC" = 0 ] || { tail -40 "$O/build.log"; echo "BUILD FAILED"; exit 1; }
printf 'build\t%.2f\t0\t0\t0\n' "$(awk -v a="$B1" -v b="$B0" 'BEGIN{print a-b}')" >> "$STG"
grep -E 'BUILD PASS' "$O/build.log"
if grep -lE 'sorry|native_decide|ofReduceBool' "$DFILE" RHE/E_${T}*.lean "RHE/X_$T.lean"; then echo "FORBIDDEN CONSTRUCT in generated source"; exit 1; fi
if grep -lE "declaration uses 'sorry'|unknown constant|unknown identifier|error:" out/logs/$DMOD.log out/logs/RHE.E_${T}*.log out/logs/RHE.X_$T.log; then echo "ERROR/SORRY in a module log"; exit 1; fi
grep -h "depends on axioms" "out/logs/RHE.X_$T.log" | tee "$O/axioms.txt"
[ "$(wc -l < "$O/axioms.txt")" = 2 ] || { cat "out/logs/RHE.X_$T.log"; echo "axiom lines missing"; exit 1; }
python3 -I - "$O/axioms.txt" <<'PY'
import sys, re
L = open(sys.argv[1]).read().strip().split('\n'); assert len(L) == 2
d = lambda l: set(x.strip() for x in re.search(r'\[(.*)\]', l).group(1).split(','))
ok = {'propext', 'Classical.choice', 'Quot.sound'}
assert d(L[0]) <= ok, ('DICT_chk non-standard', L[0])
assert d(L[1]) == ok, ('item_good axioms are not EXACTLY propext/Classical.choice/Quot.sound', L[1])
print('axioms: DICT_chk standard subset; item_good EXACTLY propext, Classical.choice, Quot.sound')
PY
J1=$(date +%s)
NODES=$(grep -E '^nodes ' "$O/conv.log" | head -1 | sed 's/nodes \([0-9]*\).*/\1/'); [ -n "$NODES" ] || NODES=$(sed -n 's/.*nodes \([0-9]*\) root.*/\1/p' "$O/mkmod.txt" | head -1)
B=$(awk -F'\t' '$1=="build"{print $2}' "$O/stages.tsv"); C=$(awk -F'\t' '$1=="conv"{print $2}' "$O/stages.tsv"); E=$(awk -F'\t' '$1=="eval"{print $2}' "$O/stages.tsv")
{ printf 'cell\titem\tnodes\tmodules\tworkers\tsplitn\tconv_s\teval_s\tbuild_s\tjob_wall_s\tms_per_node_job\tms_per_node_build\tstmt16\ttok16\tdecls\tshared\n'
  printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$CELL" "$ID" "$NODES" "$(wc -l < "$O/modules.list")" "$WORKERS" "$SPLITN" "$C" "$E" "$B" "$((J1 - J0))" \
    "$(awk -v w=$((J1-J0)) -v n="$NODES" 'BEGIN{printf "%.2f", w*1000/n}')" "$(awk -v w="$B" -v n="$NODES" 'BEGIN{printf "%.2f", w*1000/n}')" "$(awk '$1=="stmt16"{print $2}' "$O/hashes.txt")" "$(awk '$1=="tok16"{print $2}' "$O/hashes.txt")" "$(awk '$1=="decls"{print $2}' "$O/hashes.txt")" "$(cut -d' ' -f2 "$O/audit_shared.txt")"; } > "$O/result.tsv"
cat "$O/result.tsv"; echo "ST7R K2 ITEM $ID cell $CELL PASS"
