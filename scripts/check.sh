#!/usr/bin/env bash
# Runs every verification check.
# Usage, from any folder: bash scripts/check.sh
set -uo pipefail
cd "$(dirname "$0")/.." || exit 1
failed=0

echo "== 1/6 Every file in Blackwell/ is imported by Blackwell.lean"
if lake exe mk_all --check; then
  echo "PASS"
else
  echo "FAIL: add the missing imports to Blackwell.lean (or run: lake exe mk_all)"
  failed=1
fi

echo "== 2/6 The files that state the main theorem have not changed"
# These files determine what the main theorem says. scripts/statement.sha256 holds
# a fingerprint of each, which any edit changes, even one to a comment. After an
# edit that was intended and reviewed, record the new fingerprints with
#   shasum -a 256 FILES > scripts/statement.sha256
# where FILES are the files below, in this order.
statement_files=(
  Blackwell/Language.lean Blackwell/ZF.lean Blackwell/Internal.lean Blackwell/BlackwellGames.lean
  Blackwell/Statement.lean Blackwell/Sentences.lean Blackwell/Derivation.lean
  Blackwell/MainTheorem.lean
)
if diff scripts/statement.sha256 <(shasum -a 256 "${statement_files[@]}"); then
  echo "PASS"
else
  echo "FAIL: the files named above differ from the recorded version (<: recorded, >: now)"
  failed=1
fi

echo "== 3/6 The libraries are the pinned versions, with no file edited or added"
# lake-manifest.json records the exact version of every library. Only the source
# is compared. Step 6 checks the compiled proofs that the main theorem uses.
libraries_ok=1
pinned=$(awk -F'"' '$2 == "rev" { rev = $4 }
  $2 == "name" && rev != "" { gsub(/«|»/, "", $4); print $4, rev; rev = "" }' \
  lake-manifest.json | sort)
found=$(for dir in .lake/packages/*/; do
  echo "$(basename "$dir") $(git -C "$dir" rev-parse HEAD)"
done | sort)
if [ -z "$pinned" ] || ! diff <(echo "$pinned") <(echo "$found"); then
  echo "The libraries named above are not at the pinned version (<: pinned, >: found)"
  libraries_ok=0
fi
for dir in .lake/packages/*/; do
  if ! changes=$(git -C "$dir" status --porcelain --untracked-files=normal) ||
      [ -n "$changes" ]; then
    echo "Edited or added files in $dir"
    echo "$changes"
    libraries_ok=0
  fi
done
if [ "$libraries_ok" -eq 1 ]; then
  echo "PASS: $(wc -l <<<"$pinned" | tr -d ' ') libraries"
else
  echo "FAIL: see above"
  failed=1
fi

echo "== 4/6 The project compiles, with no 'sorry' warnings"
# The log is searched as well because an unnamed 'example' leaves no
# declaration behind for step 5 to inspect.
if log=$(lake build Blackwell 2>&1); then
  echo "$log"
  if grep -qE "declaration uses .?sorry" <<<"$log"; then
    echo "FAIL: incomplete proofs, see the warnings above"
    failed=1
  else
    echo "PASS"
  fi
else
  echo "$log"
  echo "FAIL: the project does not compile, so the next steps cannot run"
  exit 1
fi

echo "== 5/6 No incomplete proofs or unauthorized axioms"
if lake env lean scripts/CheckAxioms.lean; then
  echo "PASS"
else
  echo "FAIL: see the errors above"
  failed=1
fi

echo "== 6/6 The main theorem passes two kernels that start from nothing"
# Step 5 cannot see a declaration that was added without kernel checking, so the
# option that allows this must not occur in our files or in the build settings,
# and the main theorem is checked again.
if grep -rn "skipKernelTC" Blackwell Blackwell.lean lakefile.*; then
  echo "FAIL: kernel checking is switched off in the lines above"
  failed=1
elif bash scripts/kernel_check.sh; then
  echo "PASS"
else
  echo "FAIL: see the errors above"
  failed=1
fi

echo
if [ "$failed" -eq 0 ]; then echo "All checks passed."; else echo "Some checks failed."; fi
exit "$failed"
