#!/bin/bash
# st7r_job2.sh (recipe pre-test variant of st7r_job.sh; st7r_job.sh stays the baseline script).  Extra env knobs: SPLITN (chunks per module, default 40 = base), TERMPF=1 (term proof for the empty hole list instead of `by simp at hT`),
#   NOPROF=1 (no profiler options in the chunk modules), plus peak-footprint sampling (par_build_st7r.py), the head (serial pre-build) wall, statement/dictionary/token hashes and a tightened negative-control check.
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
# READER=rv (env): the packed verified reader (WLeafRV12 chunk_closedRV, no dictionary): no dictionary conversion/eval/module; a Par module RHE.P_<tag> replaces RHDict.D_<tag>; kind-2 chunks (if any) fall back to R4.
# Nothing generated is stored in git.  The item theorem is  item_good : CascOKOn hdrSt7R [0..6] -> Good PAR (GoalW hdrSt7R) T0 : the cascade facts hC stay a HYPOTHESIS in this pilot.
# LANE POOL (ROUND7/LANE_POOL): copy of st7r_job2.sh with PHASE=all|prep|post.  all = identical to st7r_job2.sh.  prep = steps 1-5 (conversion, module generation, statement gate), writes $O/prep.env and stops before the build.
#   post = steps 7-8 (axioms, forbidden constructs, result row) after the pool builder (scripts/ci/par_pool_st7r.py) wrote $O/pool.done (rc, build start/end epoch), $O/build.log, out/peak-st7r-ID.txt and the ledger.  Same modules, same imports, same checks.
set -eo pipefail
PHASE="${PHASE:-all}"
ID="$1"; WORKERS="${2:-1}"; NEG="${3:-0}"; T="${ID:0:8}"; SPLITN="${SPLITN:-40}"; TERMPF="${TERMPF:-0}"; NOPROF_ARG="${NOPROF:-0}"; unset NOPROF; CELL="${CELL:-x}"; READER="${READER:-rd}"; FUSED="${FUSED:-0}"; ASYNC_ARG="${ASYNC:-0}"; unset ASYNC; MAXN="${MAXN:-100}"; LEANFL="${LEANFL:-}"
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"; cd "$ROOT"
O="out/st7r/$ID"; [ "$PHASE" = post ] || rm -rf "$O"; mkdir -p "$O/it/items" "$O/it/pieces" out/logs RHDict RHE
SRC="${SRCDIR:-data/st7r_pilot/it_$ID}"
if [ "$PHASE" != post ]; then
[ -d "$SRC" ] || { echo "unknown item $ID"; exit 1; }
cp "${HDRFILE:-data/st7r_pilot/hdr.txt}" "$O/it/hdr.txt"; cp "$SRC"/items/* "$O/it/items/"; cp "$SRC"/pieces/* "$O/it/pieces/"; cp "$SRC"/done.log "$SRC"/queue.log "$SRC"/seed.done "$O/it/"
fi
W="rust/wconv2/target/release/wconv2"; R="rust/wconv2/target/release/rhtools"
OUT=.lake/build/lib/lean; LP="$(lake env printenv LEAN_PATH)"; LEAN="$(lake env which lean)"
case "$(uname)" in Darwin) TV='-l' ;; *) TV='-v' ;; esac
STG="$O/stages.tsv"; [ "$PHASE" = post ] || printf 'stage\twall_s\tuser_s\tsys_s\tmaxrss_kb\n' > "$STG"
stage() {   # stage NAME cmd... : run with /usr/bin/time, append a row (stdout of cmd is passed through)
  local n="$1"; shift; local t0; t0=$(date +%s.%N)
  ${TIMEBIN:-/usr/bin/time} -f '%U %S %M' -o "$O/t.$n" "$@"
  local t1; t1=$(date +%s.%N)
  awk -v n="$n" -v w="$(awk -v a="$t1" -v b="$t0" 'BEGIN{print a-b}')" 'NR==1{printf "%s\t%.2f\t%s\t%s\t%s\n", n, w, $1, $2, $3}' "$O/t.$n" >> "$STG"
}
echo "cell $CELL fused $FUSED async $ASYNC_ARG maxn $MAXN leanfl [$LEANFL] splitn $SPLITN termpf $TERMPF noprof $NOPROF_ARG item $ID tag $T workers $WORKERS neg $NEG host $(uname -m) $(lscpu | grep -i 'model name' | head -1 | sed 's/.*: *//') nproc $(nproc) load $(cut -d' ' -f1-3 /proc/loadavg)"
J0=$(date +%s)
if [ "$PHASE" != post ]; then   # ---- steps 1-5 (prep) ----
# 1. parmax pass, 2. conversion with dictionary
if [ "$READER" = rv ] || [ "$READER" = rd ] || [ "$READER" = kc2 ]; then DICTARG=""; else DICTARG="dict=$O/d"; fi
if [ "$READER" = rd ]; then DICTARG="$DICTARG rd=1"; fi   # DIRECT_LEAF: converter emits the dominance leaf (flag 6)
if [ "$READER" = kc2 ]; then   # KC2_PIPE: converter emits the KC2 token stream (nonce on every token); St7R Par fixed to 88,13,12,54,7 (the Par of KC2.PAR); fused conversion only; KC2CHECK=1 also runs the exact reference checker inside the converter
  [ "$FUSED" = 1 ] || { echo "READER=kc2 needs FUSED=1"; exit 1; }
  # KC2PAR=narrow (default): Par 88,13,12,54,7 = KC2.PAR (ParFinal); KC2PAR=wide: Par 88,13,13,59,7 = KC2.PAR2 (ParWide), for the big items (PARMAX MB up to 58); one Par per job
  case "${KC2PAR:-narrow}" in wide) KCPARV=88,13,13,59,7; KCMOD=ParWide; KCTHM="KC2.chunk_closedKC_PAR2'";; *) KCPARV=88,13,12,54,7; KCMOD=ParFinal; KCTHM="KC2.chunk_closedKC_PAR'";; esac
  [ -f .lake/build/lib/lean/LRSpectrumFull/Delta5/N7/KC2/$KCMOD.olean ] || { echo "KC2 soundness chain (LRSpectrumFull.Delta5.N7.KC2.$KCMOD) is not built"; exit 1; }
  DICTARG="$DICTARG kc2=1 par=$KCPARV"; [ "${KC2CHECK:-0}" = 1 ] && DICTARG="$DICTARG kc2check=1"
fi
if [ "$FUSED" = 1 ]; then   # ST7R_FUSED: ONE walk; the converter packs at the end with the lane widths of the whole item (D2 width fix inside the converter)
  printf 'conv0\t0\t0\t0\t0\n' >> "$STG"
  stage conv bash -c "$W $O/it $O/x pieces=$ID maxnodes=$MAXN renonce=1 audit=1 fused=1 $DICTARG > $O/conv.log 2>$O/conv.err; rc=\$?; grep -h FUSED $O/conv.err >> $O/conv.log; exit \$rc"
else
stage conv0 bash -c "$W $O/it $O/nowrite pieces=$ID maxnodes=$MAXN nowrite=1 renonce=1 2>&1 | grep '^PARMAX' > $O/parmax.txt"
PAR=$(sed 's/PARMAX \[//; s/\]//; s/ //g' "$O/parmax.txt"); echo "PAR=$PAR"; [ -n "$PAR" ]
PAR=$(echo "$PAR" | awk -F, '{w=int(($4+$3+16+7)/8)*8; if (w>$1) $1=w; printf "%s,%s,%s,%s,%s", $1,$2,$3,$4,$5}' OFS=,)   # D2: W >= roundup8(MB+BE+16) so that parOK holds when MB and BE maxima come from different chunks
echo "PAR(after D2 fix)=$PAR"
stage conv bash -c "$W $O/it $O/x pieces=$ID maxnodes=$MAXN renonce=1 audit=1 par=$PAR $DICTARG > $O/conv.log 2>&1"
fi
grep -E '^(chunks|nodes|PARMAX|AUDIT|DICT|round-trip)' "$O/conv.log" | cut -c1-200
grep -q ' errors 0 ' "$O/conv.log" || { tail -5 "$O/conv.log"; echo "CONVERTER ERRORS"; exit 1; }
grep -q 'shared 0' "$O/conv.log" || { echo "AUDIT: shared low64 words"; exit 1; }
# 3. dictionary entry evaluation (verified reader, compiled #eval)
if [ "$READER" = rv ] || [ "$READER" = rd ] || [ "$READER" = kc2 ]; then DMOD="RHE.P_$T"; DFILE="RHE/P_$T.lean"; DTHM="RHE.P_$T.HDRV"; DARG="RV:P_$T"; [ "$READER" = rd ] && DARG="RD:P_$T"; [ "$READER" = kc2 ] && DARG="KC:P_$T"; mkdir -p "$O/d"; printf 'eval\t0\t0\t0\t0\n' >> "$STG"
else DMOD="RHDict.D_$T"; DFILE="RHDict/D_$T.lean"; DTHM="RHDict.D_$T.DICT_chk"; DARG="D_$T"
"$R" evalmk "$O/d"
stage eval bash -c "LEAN_PATH=$PWD/$OUT:$LP $LEAN $O/d/DictEval.lean > $O/d/FT.txt 2> $O/d/FT.err < /dev/null"
[ -s "$O/d/FT.txt" ] && ! grep -q FAIL "$O/d/FT.txt" || { head -5 "$O/d/FT.err" "$O/d/FT.txt"; echo "DICT EVAL FAILED"; exit 1; }
# 4. dictionary module, 5. chunk modules
"$R" mkdict "$O/d" "D_$T" 1 32 | tail -1
cp "$O/d/D_$T.lean" "RHDict/D_$T.lean"
fi
HCH=""
if [ "$TERMPF" = 1 ]; then   # pick, by a tiny elaboration test, the first term proof of the empty hole list that Lean accepts (statements are not touched)
  LPX="$PWD/$OUT:$LP"
  for cand in '(fun T hT => nomatch hT)' '(fun T hT => absurd hT (List.not_mem_nil _))' '(fun T hT => absurd hT List.not_mem_nil)' '(fun T hT => (List.not_mem_nil hT).elim)'; do
    printf 'import Mathlib\nexample (p : ℕ → Prop) : ∀ T, T ∈ ([] : List ℕ) → p T := %s\n' "$cand" > "$O/TermPf.lean"
    if LEAN_PATH=$LPX $LEAN "$O/TermPf.lean" > "$O/TermPf.out" 2>&1; then HCH="$cand"; break; fi
  done
  [ -n "$HCH" ] || { cat "$O/TermPf.out"; echo "TERMPF: no candidate term proof elaborates"; exit 1; }
  echo "TERMPF chosen: $HCH"
fi
if [ "$NOPROF_ARG" = 1 ]; then export NOPROF=1; fi
if [ "$ASYNC_ARG" = 1 ]; then export ASYNC=1; export LEANFLAGS="$LEANFL"; fi
if [ -n "$HCH" ]; then export HCHNIL="$HCH"; else unset HCHNIL; fi
DICTDIR="$O/d" SPLIT=$SPLITN TOKDEF=1 LINT0=1 "$R" mkmod "E_$T" "$DARG" "RHE/E_$T.lean" "$O"/x/*.qchunk | tee "$O/mkmod.txt"
MODS=$(sed 's/.*modules //' "$O/mkmod.txt" | tr ',' ' '); LAST=$(echo $MODS | tr ' ' '\n' | tail -1)
# check module: axioms of the dictionary check and of the item theorem
cat > "RHE/X_$T.lean" <<LEAN
import Mathlib
import $DMOD
import RHE.$LAST
#check @RHE.$LAST.item_good
#print axioms $DTHM
$( [ "$READER" = kc2 ] && { [ "${KC2PAR:-narrow}" = wide ] && echo "#print axioms KC2.chunk_closedKC_PAR2'" || echo "#print axioms KC2.chunk_closedKC_PAR'"; } )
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
python3 -I - "$T" "$O" "$DFILE" <<'PY2'
import re, glob, hashlib, sys
T, O = sys.argv[1], sys.argv[2]
dec, tok, nstmt = [], [], 0
for f in sorted(glob.glob('RHE/E_%s_*.lean' % T)):
    for l in open(f, encoding='utf-8'):
        l = l.rstrip('\n')
        if l.startswith(('theorem good_', 'theorem item_good', 'noncomputable def T0_')): dec.append(l)
        elif l.startswith('tokdef toks'): tok.append(l)
dec.sort(); tok.sort()
open(O + '/decl.txt', 'w').write('\n'.join(dec) + '\n')
h = lambda L: hashlib.sha256('\n'.join(L).encode()).hexdigest()[:16]
dd = hashlib.sha256(open(sys.argv[3], 'rb').read()).hexdigest()[:16]
open(O + '/hashes.txt', 'w').write('stmt16 %s\ntok16 %s\ndict16 %s\ndecls %d\ntokdefs %d\n' % (h(dec), h(tok), dd, len(dec), len(tok)))
print('hashes', open(O + '/hashes.txt').read().replace('\n', ' '))
PY2
# ST7R_PROD: statement gate modulo the T0 literals (scripts/ci/st7r_stmt_gate.py), rd_fallback report, optional reference check (STMTREF = tsv rows: id stmt_mod16 cells16)
PARW=$(python3 -I scripts/ci/st7r_stmt_gate.py parw "$O/conv.log")
read _a SM16 _b CE16 _c GND _d GNT <<< "$(python3 -I scripts/ci/st7r_stmt_gate.py hash "$O/decl.txt" "$PARW")"
RDL=$(sed -n 's/.*rd_leaves \([0-9]*\) rd_fallback \([0-9]*\).*/\1/p' "$O/conv.log" | tail -1); RDF=$(sed -n 's/.*rd_leaves \([0-9]*\) rd_fallback \([0-9]*\).*/\2/p' "$O/conv.log" | tail -1)
if [ "$READER" = rd ] || [ "$READER" = kc2 ]; then
  [ -n "$RDL" ] || { echo "RD: converter printed no rd_leaves line (not in dominance mode?)"; exit 1; }
  if [ "$RDF" != 0 ] && [ "${RD_FALLBACK_FATAL:-0}" = 1 ]; then echo "RD FALLBACK: $RDF leaves took the flag-4 path"; exit 1; fi
fi
ROOT16=$(python3 -I scripts/ci/st7r_stmt_gate.py root "$O/decl.txt" "$PARW" | awk '{print $2}')
printf 'stmt_mod16 %s\ncells16 %s\nparw %s\nrd_leaves %s\nrd_fallback %s\nroot16 %s\n' "$SM16" "$CE16" "$PARW" "${RDL:--}" "${RDF:--}" "$ROOT16" >> "$O/hashes.txt"
echo "GATE stmt_mod16 $SM16 cells16 $CE16 parw $PARW rd_leaves ${RDL:--} rd_fallback ${RDF:--}"
if [ "${ENGINE_REUSE:-0}" = 1 ]; then   # REUSE_PIPE: a reuse tree has other chunking, hence other hole theorems: the whole-decl gate does not apply; the ITEM statement (item_good + root cell T0_0, root16) is compared with data/st7r/rootref.tsv
  if [ -f data/st7r/rootref.tsv ] && awk -v id="$ID" '$1==id{f=1} END{exit !f}' data/st7r/rootref.tsv; then
    awk -v id="$ID" -v a="$ROOT16" '$1==id{ if ($2==a) ok=1; else bad=1 } END{ exit (ok && !bad) ? 0 : 1 }' data/st7r/rootref.tsv || { echo "ROOT STATEMENT GATE FAILED for $ID: root16 $ROOT16 differs from data/st7r/rootref.tsv"; exit 1; }
    echo "ROOT STATEMENT GATE OK root16 $ROOT16"
  else echo "ROOT STATEMENT GATE: no reference row for $ID (recorded only): root16 $ROOT16"; fi
elif [ -n "${STMTREF:-}" ] && [ -f "$STMTREF" ] && awk -v id="$ID" '$1==id{f=1} END{exit !f}' "$STMTREF"; then
  awk -v id="$ID" -v a="$SM16" -v b="$CE16" '$1==id{ if ($2==a && $3==b) ok=1; else bad=1 } END{ exit (ok && !bad) ? 0 : 1 }' "$STMTREF" || { echo "STATEMENT GATE FAILED for $ID: (stmt_mod16,cells16)=($SM16,$CE16) differs from $STMTREF"; exit 1; }
  echo "STATEMENT GATE OK against $STMTREF"
else echo "STATEMENT GATE: no reference row for $ID (recorded only)"; fi
{ echo "$DMOD"; for m in $MODS; do echo "RHE.$m"; done; echo "RHE.X_$T"; } > "$O/modules.list"
echo "modules: $(wc -l < "$O/modules.list"), generated source $(du -sk $DFILE RHE/E_${T}_*.lean | awk '{s+=$1} END{print s}') KB"
if [ -n "$DRY" ]; then echo DRY; exit 0; fi
if [ "$PHASE" = prep ]; then
  printf 'J0=%s\nHEAD_S=%s\nDMOD=%s\nDFILE=%s\nDTHM=%s\nLAST=%s\nMODS="%s"\n' "$J0" "$(( $(date +%s) - J0 ))" "$DMOD" "$DFILE" "$DTHM" "$LAST" "$MODS" > "$O/prep.env"; echo "PREP DONE $ID"; exit 0
fi
else   # PHASE=post: state of the prep phase
  . "$O/prep.env"; set +e; read RC B0 B1 < "$O/pool.done"; set -e; HEAD_S="${HEAD_S}"
fi
# 6. kernel check of everything
if [ "$PHASE" != post ]; then
B0=$(date +%s.%N); HEAD_S=$(awk -v a="$B0" -v b="$J0" 'BEGIN{printf "%.1f", a-b}'); set +e
python3 -I scripts/ci/par_build_st7r.py "$O/modules.list" "st7r-$ID" "$WORKERS" > "$O/build.log" 2>&1; RC=$?
set -e; B1=$(date +%s.%N)
fi
if [ "$NEG" = 1 ]; then   # tightened negative control (NEGCTL/REPORT.md): never match profiler lines; the failing module must be the LAST one, the error line must be a `by decide +kernel` line
  [ "$RC" != 0 ] || { echo "NEGATIVE CONTROL: the build SUCCEEDED (it must fail)"; exit 1; }
  grep -E '^BUILD FAIL' "$O/build.log" | head -2
  grep -qE "^BUILD FAIL RHE\.$LAST rc" "$O/build.log" || { echo "NEG: the failing module is not $LAST"; tail -20 "$O/build.log"; exit 1; }
  LG="out/logs/RHE.$LAST.log"
  grep -E "^RHE/[A-Za-z0-9_]+\.lean:[0-9]+:[0-9]+: error:" "$LG" > "$O/neg_errors.txt" || { echo "NEG: no error line in $LG"; tail -20 "$LG"; exit 1; }
  ! grep -vE "^RHE/$LAST\.lean:" "$O/neg_errors.txt" || { echo "NEG: error lines outside $LAST"; exit 1; }
  ! grep -qiE "unknown|unexpected|expected|import|deterministic timeout|out of memory|elaboration function" "$O/neg_errors.txt" || { echo "NEG FOR THE WRONG REASON"; cat "$O/neg_errors.txt"; exit 1; }
  LN=$(head -1 "$O/neg_errors.txt" | cut -d: -f2); sed -n "${LN}p" "RHE/$LAST.lean" | grep -q 'by decide +kernel' || { echo "NEG: error line $LN is not a by-decide-kernel line"; sed -n "${LN}p" "RHE/$LAST.lean" | cut -c1-200; exit 1; }
  head -1 "$O/neg_errors.txt" | cut -c1-200
  echo "ST7R NEG $ID OK (build failed in $LAST at line $LN, a 'by decide +kernel' line, no other error kind)"; exit 0
fi
[ "$RC" = 0 ] || { tail -40 "$O/build.log"; echo "BUILD FAILED"; exit 1; }
printf 'build\t%.2f\t0\t0\t0\n' "$(awk -v a="$B1" -v b="$B0" 'BEGIN{print a-b}')" >> "$STG"
grep -E 'BUILD PASS' "$O/build.log"
# 7. forbidden constructs and axioms
if grep -lE 'sorry|native_decide|ofReduceBool' "$DFILE" RHE/E_${T}_*.lean "RHE/X_$T.lean"; then echo "FORBIDDEN CONSTRUCT in generated source"; exit 1; fi
if grep -lE "declaration uses 'sorry'|unknown constant|unknown identifier|error:" out/logs/$DMOD.log out/logs/RHE.E_${T}_*.log out/logs/RHE.X_$T.log; then echo "ERROR/SORRY in a module log"; exit 1; fi
grep -h "depends on axioms" "out/logs/RHE.X_$T.log" | tee "$O/axioms.txt"
[ "$(wc -l < "$O/axioms.txt")" = "$([ "$READER" = kc2 ] && echo 3 || echo 2)" ] || { cat "out/logs/RHE.X_$T.log"; echo "axiom lines missing"; exit 1; }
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
read DU DS DM <<< "$(sumt x out/time-$DMOD.txt)"
read EU ES EM <<< "$(sumt x $(ls out/time-RHE.E_${T}_*.txt))"
read XU XS XM <<< "$(sumt x out/time-RHE.X_$T.txt)"
prof() { cat $2 | grep -E "^(\s*)$1" | awk '{v=$NF; if(v ~ /ms$/){sub("ms","",v)} else if(v ~ /s$/){sub("s","",v); v=v*1000}; s+=v} END{printf "%d", s}'; }
EL=$(cat out/logs/RHE.E_${T}_*.log | { grep took || true; } | { grep elaboration || true; } | awk '{v=$NF; if(v ~ /ms$/){sub("ms","",v)} else if(v ~ /s$/){sub("s","",v); v=v*1000}; s+=v} END{printf "%d", s}')
KE=$(cat out/logs/RHE.E_${T}_*.log | { grep took || true; } | { grep 'type checking' || true; } | awk '{v=$NF; if(v ~ /ms$/){sub("ms","",v)} else if(v ~ /s$/){sub("s","",v); v=v*1000}; s+=v} END{printf "%d", s}')
NODES=$(sed -n 's/.*nodes \([0-9]*\) root.*/\1/p' "$O/mkmod.txt" | head -1); CH=$(sed -n 's/^chunks \([0-9]*\) .*/\1/p' "$O/mkmod.txt" | head -1); TK=$(sed -n 's/^chunks [0-9]* tokens \([0-9]*\) .*/\1/p' "$O/mkmod.txt")
ENT=$(sed -n 's/^DICT entries \([0-9]*\) .*/\1/p' "$O/conv.log"); RE=$(sed -n 's/^DICT .* reuse \([0-9.]*\)$/\1/p' "$O/conv.log")
NM=$(echo $MODS | wc -w)
add() { awk -v a="$*" 'BEGIN{n=split(a,x," "); s=0; for(i=1;i<=n;i++) s+=x[i]; printf "%.2f", s}'; }
st() { awk -F'\t' -v s="$1" -v c="$2" '$1==s{print $c}' "$STG"; }
PK="out/peak-st7r-$ID.txt"; pk() { awk -v k="$1" '$1==k{print $2}' "$PK"; }
hv() { awk -v k="$1" '$1==k{print $2}' "$O/hashes.txt"; }
printf 'cell\titem\tnodes\tchunks\ttokens\tentries\treuse\tmodules\tworkers\tsplitn\ttermpf\tnoprof\tconv_s\teval_user_sys_s\tdict_user_sys_s\tchunkmods_user_sys_s\tcheck_user_sys_s\telab_ms\tkernel_ms\tbuild_wall_s\tjob_wall_s\thead_wall_s\tconv_wall_s\teval_wall_s\tmaxrss_mb\tpeak_anon_mb\tpeak_used_mb\tmin_avail_mb\tpeak_swap_mb\tmax_lean\tstmt16\ttok16\tdict16\tdecls\tstmt_mod16\tcells16\trd_leaves\trd_fallback\tparw\n' > "$O/result.tsv"
printf '%s\t' "$CELL" "$ID" "$NODES" "$CH" "$TK" "$ENT" "$RE" "$NM" "$WORKERS" "$SPLITN" "$TERMPF" "$NOPROF_ARG" >> "$O/result.tsv"
printf '%s\t' "$(add $(st conv0 3) $(st conv0 4) $(st conv 3) $(st conv 4))" "$(add $(st eval 3) $(st eval 4))" "$(add $DU $DS)" "$(add $EU $ES)" "$(add $XU $XS)" \
  "$EL" "$KE" "$(st build 2)" "$((J1 - J0))" "$HEAD_S" "$(add $(st conv0 2) $(st conv 2))" "$(st eval 2)" "$(( (DM > EM ? DM : EM) / 1024 ))" "$(pk peak_sum_rssanon_mb)" "$(pk peak_used_mb)" "$(pk min_memavailable_mb)" "$(pk peak_swap_mb)" "$(pk max_concurrent_lean)" "$(hv stmt16)" "$(hv tok16)" "$(hv dict16)" >> "$O/result.tsv"
printf '%s\t' "$(hv decls)" "$(hv stmt_mod16)" "$(hv cells16)" "$(hv rd_leaves)" "$(hv rd_fallback)" >> "$O/result.tsv"; printf '%s\n' "$(hv parw)" >> "$O/result.tsv"
cat "$O/result.tsv"
echo "ST7R ITEM $ID cell $CELL PASS"
