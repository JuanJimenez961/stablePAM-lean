#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
lake build
for file in scripts/AxiomScan.lean scripts/Instances.lean scripts/AdversarialChecks.lean scripts/checks/*.lean
do
  printf '\nChecking %s\n' "$file"
  lake env lean "$file"
done
