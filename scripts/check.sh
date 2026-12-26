#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

lean --version
lake build JLL
lake env lean -DwarningAsError=true Audit.lean

# Require the public entry point to cover every proof file.
shopt -s globstar nullglob
expected=()
for path in JLL/**/*.lean; do
    module=${path%.lean}
    expected+=("${module//\//.}")
done
lake env lean -DwarningAsError=true --run Replay.lean "${expected[@]}"
