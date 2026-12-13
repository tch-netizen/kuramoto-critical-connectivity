#!/usr/bin/env bash
# Run at the project root on a fresh Ubuntu runner, before restoring any project objects.
set -euo pipefail

curl --retry 3 --proto '=https' --tlsv1.2 -fsSL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh |
  sh -s -- -y --default-toolchain none
export PATH="$HOME/.elan/bin:$PATH"
echo "$HOME/.elan/bin" >> "$GITHUB_PATH"
elan toolchain install "$(tr -d '\r\n' < lean-toolchain)"
lean --version

# Only Mathlib dependency archives are shared. A successful fetch alone
# does not guarantee that a module importing all of Mathlib will load.
export MATHLIB_CACHE_DIR="$PWD/.lake/mathlib-cache"
mkdir -p "$MATHLIB_CACHE_DIR"
for attempt in 1 2 3; do
  if lake exe cache get && printf 'import Mathlib\n' | lake env lean --stdin; then
    git diff --exit-code -- lake-manifest.json
    exit 0
  fi
  if (( attempt < 3 )); then
    echo "Mathlib cache incomplete on attempt $attempt. Retrying."
    sleep "$((attempt * 30))"
  fi
done
echo "Failed to import pinned Mathlib." >&2
exit 1
