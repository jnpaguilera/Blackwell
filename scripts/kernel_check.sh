#!/usr/bin/env bash
# Checks the main theorem again, independently of the build.
# Usage, from any folder: bash scripts/kernel_check.sh   (after `lake build`)
#
# `#print axioms` trusts that every declaration was checked when it was added.
# This script does not: it writes the main theorem and everything it
# depends on, including the parts from Mathlib and Foundation, to a text file, and
# two programs check that file from an empty environment:
#   * leanchecker, Lean's own kernel;
#   * nanoda, a separately written type checker that is only allowed to accept
#     the three standard axioms.
# All programs are part of the Lean toolchain. The file (about 115 MB) is written
# to .lake/kernel-check, which is not under version control.
set -euo pipefail
cd "$(dirname "$0")/.."
bin=$(dirname "$(lake env which lean)")
for tool in leanexport leanchecker nanoda_bin; do
  [ -x "$bin/$tool" ] || { echo "FAIL: $tool is not in this Lean toolchain"; exit 1; }
done
dir="$PWD/.lake/kernel-check"
mkdir -p "$dir"
lake env "$bin/leanexport" Blackwell.MainTheorem -- \
  Blackwell.zf_derives_determinacy Blackwell.determinacyStatement \
  Blackwell.exists_realField > "$dir/main.export"
cat > "$dir/nanoda.json" <<JSON
{ "export_file_path": "$dir/main.export", "use_stdin": false, "num_threads": 4,
  "stack_size_bytes": 536870912, "nat_extension": true, "string_extension": true,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true, "print_success_message": true, "pp_to_stdout": false }
JSON
echo "leanchecker:"
"$bin/leanchecker" --from-export "$dir/main.export" | tail -1
echo "nanoda:"
"$bin/nanoda_bin" "$dir/nanoda.json" | grep "Checked"
