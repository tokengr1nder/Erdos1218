#!/usr/bin/env bash
# Copyright 2026 Tokengrinder.
# SPDX-License-Identifier: GPL-3.0-only
# Check the published source in a new directory with the pinned Lean toolchain.
set -Eeuo pipefail
trap 'echo "Verification failed at line $LINENO" >&2' ERR
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
for cmd in git jq lean lake awk diff; do
  command -v "$cmd" >/dev/null || { echo "Missing $cmd" >&2; exit 1; }
done

pin=4bcb7e30d5b49d8d753a7b5048cf07170bf4c728
url=${FC_REPOSITORY:-https://github.com/google-deepmind/formal-conjectures.git}
work=$(mktemp -d "$PWD/.verify-XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
fc="$work/upstream"
out="$work/olean"
mkdir "$out"
git init -q "$fc"
git -C "$fc" fetch -q --no-tags --depth=1 "$url" "$pin"
git -C "$fc" checkout -q --detach FETCH_HEAD
test "$(git -C "$fc" rev-parse HEAD)" = "$pin"
# Reproduce the reviewed build independently of the Palomar toolchain.
test "$(cat "$fc/lean-toolchain")" = leanprover/lean4:v4.33.1
export ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
unit=Erdos1218Proof
src="$unit.lean"
question="$fc/FormalConjectures/ErdosProblems/1218.lean"
test "$(git hash-object "$question")" = 46af96fa789c51ef60d1614c8f456bd6495efbeb
# Compare the notice, definitions, tests, question and declaration. Omit the
# local licence lines, spaces between notice paragraphs and the historical note.
diff -u <(head -n 94 "$question" | sed '1,15{ /^$/d; };85,90d') \
        <(sed -n '1p;5,79p;2902,2906p;2913,2916p' "$src")
test "$(grep -E '^((public|meta|private) )*import ' "$src")" = 'public import FormalConjecturesUtil'
if grep -nE '\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern|run_tac)\b' "$src"; then
  echo "Unexpected proof dependency" >&2
  exit 1
fi
echo "Statement and targets match Formal Conjectures $pin"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
prefix=$(lean --print-prefix)
export PATH="$prefix/bin:$PATH"
lean --version
manifest="$fc/lake-manifest.json"
test "$(jq -r '.packages[] | select(.name=="mathlib").rev' "$manifest")" = 0df444a360eaa60ab8c11dca51a86af692955474

# Both modes use the same Lean commands below. The optional archive needs
# only the pinned package builds and a list of their revisions.
export LEAN_PATH="$out"
if [[ -n ${MATHLIB_BUILD:-} ]]; then
  ml=$(cd "$MATHLIB_BUILD" && pwd)
  diff -u <(jq -c '[.packages[] | [.name,.rev]] | sort' "$manifest") \
          <(jq -c 'sort' "$ml/pins")
  libs="$ml/.lake/packages"
  export LEAN_PATH="$LEAN_PATH:$ml/.lake/build/lib/lean"
else
  df -h /
  (cd "$fc" && unset LEAN_PATH && lake exe cache get)
  libs="$fc/.lake/packages"
  ml="$libs/mathlib"
fi
test -s "$ml/.lake/build/lib/lean/Mathlib.olean" || {
  echo "Missing the pinned Mathlib build" >&2
  exit 1
}
for dir in "$libs"/*/.lake/build/lib/lean; do
  if [[ -d $dir ]]; then LEAN_PATH="$LEAN_PATH:$dir"; fi
done

# Rebuild just the transitive imports of FormalConjecturesUtil. At this
# revision, dependencies within the two libraries use public imports.
opts=(-j"$LEAN_NUM_THREADS" -DautoImplicit=false -DrelaxedAutoImplicit=false -Dpp.unicode.fun=true)
check_lean() {
  df -h / > "$work/space"
  lean "${opts[@]}" "$@"
}
declare -A done_modules=()
compile_import() {
  local name="$1" file dep path
  name=${name//«/}
  name=${name//»/}
  [[ $name =~ ^FormalConjectures(ForMathlib|Util)(\.[A-Za-z0-9_]+)*$ ]] || {
    echo "Unexpected module name $name" >&2
    exit 1
  }
  if [[ -n ${done_modules[$name]:-} ]]; then return; fi
  path=${name//.//}
  file="$fc/$path.lean"
  test -s "$file"
  while read -r dep; do
    compile_import "$dep"
  done < <(awk '/^public (meta )?import FormalConjectures/ {print $NF}' "$file")
  mkdir -p "$(dirname "$out/$path.olean")"
  echo "Compiling $name"
  check_lean --root="$fc" -o "$out/$path.olean" "$file"
  done_modules[$name]=yes
}
compile_import FormalConjecturesUtil
echo "Built ${#done_modules[@]} upstream modules"

# Compare the theorem once more in a fresh importing module, using the
# type taken directly from the pinned question. Check the axiom list too.
check_lean -DwarningAsError=true -o "$out/$unit.olean" "$src"
{
  echo 'import Erdos1218Proof'
  echo '/-! # Check the type and axioms of the colouring theorem -/'
  echo 'open Cardinal Ordinal Combinatorics Erdos1218'
  echo 'example :'
  sed -n '94p' "$question"
  echo '  exact Erdos1218.erdos_1218'
  echo '#print axioms Erdos1218.erdos_1218'
} | check_lean -DwarningAsError=true --stdin | tee "$work/axioms"
grep -Fxq "'Erdos1218.erdos_1218' depends on axioms: [propext, Classical.choice, Quot.sound]" "$work/axioms"
df -h /
leanchecker -v "$unit"
echo 'PASS  Erdos1218.erdos_1218  (statement, axioms and kernel replay)'
