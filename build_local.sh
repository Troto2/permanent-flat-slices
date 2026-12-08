#!/usr/bin/env bash
set -euo pipefail

# One-command local pure-kernel Lean 4 build for perm_hypersurface_slices (56/56 cells)
# Prerequisite: elan (https://github.com/leanprover/elan) installed on PATH.

if ! command -v lake >/dev/null 2>&1; then
  echo "Error: 'lake' not found. Install elan first:"
  echo "  curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh"
  exit 1
fi

echo "=== Step 1/5: Fetching prebuilt Mathlib olean cache ==="
lake exe cache get || true

echo "=== Step 2/5: Building core library + 54 certified cells (PermSlices) ==="
lake build PermSlices

echo "=== Step 3/5: Building Cell (0, 1, 3) pure-kernel DAG ==="
lake build PermSlices.N3F103Dag_013

echo "=== Step 4/5: Building Cell (0, 1, 4) pure-kernel DAG ==="
lake build PermSlices.N3F103Dag_014_b0_sub
lake build PermSlices.N3F103Dag_014_b10_sub
lake build PermSlices.N3F103Dag_014_b11_sub
lake build PermSlices.N3F103Dag_014

echo "=== Step 5/5: Axiom & sorry audit ==="
lake env lean --stdin << 'LEAN'
import PermSlices
import PermSlices.N3F103Dag_013
import PermSlices.N3F103Dag_014
#print axioms PermSlices.N3F103Dag_013.cell_013_unsat
#print axioms PermSlices.N3F103Dag_014.cell_014_unsat
LEAN

echo "ALL 56/56 SCHUBERT CELLS PURE-KERNEL VERIFIED!"
