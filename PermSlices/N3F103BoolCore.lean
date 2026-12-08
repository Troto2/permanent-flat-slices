/-!
# `PermSlices.N3F103BoolCore`: Zero-Mathlib Pure-Kernel `𝔽₁₀₃` Polynomial & DAG Checker Core

Pure Lean 4 Core module (zero Mathlib imports, zero `sorry`, zero `native_decide`).

Provides the 4-bit-nibble-packed sparse multivariate polynomial representation `Poly103`,
balanced binary-tree merge-sum `polySumBalanced`, adaptive multiplication `polyMulAuto103`,
and pure-Boolean verifiers `checkNullstellensatz103` and `checkPolyComb103`.

All definitions live in their canonical namespaces (`PermSlices.N3F103Certificates` and
`PermSlices.N3F103DagCore`) so compute-only DAG shard files can import solely
`PermSlices.N3F103BoolCore` (cutting per-process memory by ~1.6–2.0 GB and build time by ~20%)
while `PermSlices.N3F103Certificates` and `PermSlices.N3F103DagCore` provide the Mathlib
soundness bridge into `MvPolynomial (Fin 15) (ZMod 103)`.
-/

namespace PermSlices.N3F103Certificates

/-- Check that every base-16 digit (nibble) `k < 15` of `m` is `≤ bound`, and `m < 16^15`. -/
def nibblesLeAux (m bound : Nat) : Nat → Bool
  | 0 => m == 0
  | k + 1 => (m % 16 ≤ bound) && nibblesLeAux (m / 16) bound k

def nibblesLe (m bound : Nat) : Bool := nibblesLeAux m bound 15

/-- Sparse polynomial in `𝔽₁₀₃[x₀, …, x₁₄]`: sorted list of `(packed_monomial, coeff)` pairs. -/
abbrev Poly103 := List (Nat × Nat)

/-- Fuel-indexed structurally recursive linear-time merge-add of two sorted sparse polynomials
    modulo `103`. On fuel exhaustion it falls back to `p ++ q`, so `toPoly103` is preserved
    unconditionally for every `fuel : Nat`. -/
def polyAdd103Fuel : Nat → Poly103 → Poly103 → Poly103
  | 0, p, q => p ++ q
  | _ + 1, [], q => q
  | _ + 1, p, [] => p
  | fuel + 1, (m₁, c₁) :: ps, (m₂, c₂) :: qs =>
    if m₁ < m₂ then (m₁, c₁) :: polyAdd103Fuel fuel ps ((m₂, c₂) :: qs)
    else if m₂ < m₁ then (m₂, c₂) :: polyAdd103Fuel fuel ((m₁, c₁) :: ps) qs
    else
      let c := (c₁ + c₂) % 103
      if c == 0 then polyAdd103Fuel fuel ps qs
      else (m₁, c) :: polyAdd103Fuel fuel ps qs

/-- Merge-add of two sorted sparse polynomials modulo `103` (zero `WellFounded.fix`). -/
def polyAdd103 (p q : Poly103) : Poly103 :=
  polyAdd103Fuel (p.length + q.length) p q

/-- Multiply a sparse polynomial by a single term `(m, c)` (preserving sortedness). -/
def polyMulTerm103 (m c : Nat) : Poly103 → Poly103
  | [] => []
  | (m', c') :: ps =>
    let v := (c * c') % 103
    if v == 0 then polyMulTerm103 m c ps
    else (m + m', v) :: polyMulTerm103 m c ps

/-- Multiply two sparse polynomials modulo `103`. -/
def polyMul103 (f g : Poly103) : Poly103 :=
  f.foldl (fun acc (m, c) => polyAdd103 acc (polyMulTerm103 m c g)) []

/-- Check all monomials in `p` have nibbles `≤ bound`. -/
def allNibblesLe (p : Poly103) (bound : Nat) : Bool :=
  p.all fun (m, _) => nibblesLe m bound

/-- Accumulate `∑ (g_i * f_i)` modulo `103`. -/
def sumMul103 : List Poly103 → List Poly103 → Poly103
  | [], [] => []
  | f :: fs, g :: gs => polyAdd103 (polyMul103 f g) (sumMul103 fs gs)
  | _, _ => []

/-- Pure-kernel Nullstellensatz verifier over `ZMod 103`:
    checks `fs.length == gs.length`, every generator `f` has nibbles `≤ 3`, every cofactor `g`
    has nibbles `≤ 11` (guaranteeing `3 + 11 < 16`, so no base-16 carry can occur),
    and `∑ g_i * f_i = 1`. -/
def checkNullstellensatz103 (fs gs : List Poly103) : Bool :=
  (fs.length == gs.length) &&
  (fs.all fun f => allNibblesLe f 3) &&
  (gs.all fun g => allNibblesLe g 11) &&
  (sumMul103 fs gs == [(0, 1)])

end PermSlices.N3F103Certificates

namespace PermSlices.N3F103DagCore

open PermSlices.N3F103Certificates

/-- Pairwise merge step for balanced binary-tree polynomial summation. -/
def mergePairs103 : List Poly103 → List Poly103
  | [] => []
  | [p] => [p]
  | p :: q :: rest => polyAdd103 p q :: mergePairs103 rest

/-- Fuel-indexed `O(k log k)` balanced binary-tree merge-sum modulo `103`. -/
def polySumBalancedFuel : Nat → List Poly103 → Poly103
  | 0, ps => ps.foldl polyAdd103 []
  | _ + 1, [] => []
  | _ + 1, [p] => p
  | fuel + 1, ps => polySumBalancedFuel fuel (mergePairs103 ps)

/-- Balanced binary-tree sum of a list of sparse polynomials modulo `103`. -/
def polySumBalanced (ps : List Poly103) : Poly103 :=
  polySumBalancedFuel ps.length ps

/-- Adaptive balanced sparse multiplication modulo `103`: maps over the shorter polynomial and
    combines via `polySumBalanced` (`O(k log k)`). -/
def polyMulAuto103 (f g : Poly103) : Poly103 :=
  if f.length ≤ g.length then
    polySumBalanced (f.map fun (m, c) => polyMulTerm103 m c g)
  else
    polySumBalanced (g.map fun (m, c) => polyMulTerm103 m c f)

/-- Direct index-free balanced sparse linear combination `∑ g_i * f_i`. -/
def sumMulDag103 (fs gs : List Poly103) : Poly103 :=
  polySumBalanced (List.zipWith polyMulAuto103 fs gs)

/-- Direct index-free checker for `∑ g_i * f_i = target` with `fs ≤ 4`, `gs ≤ 11`. -/
def checkPolyComb103 (fs gs : List Poly103) (target : Poly103) : Bool :=
  (fs.length == gs.length) &&
  (fs.all fun f => allNibblesLe f 4) &&
  (gs.all fun g => allNibblesLe g 11) &&
  (sumMulDag103 fs gs == target)

/-- Single-step helper for structurally recursive merge-add modulo `103`. -/
def polyAddStep (m₁ c₁ : Nat) (ps : Poly103) (recPs : Poly103 → Poly103) : Poly103 → Poly103
  | [] => (m₁, c₁) :: ps
  | (m₂, c₂) :: qs =>
    if m₁ < m₂ then (m₁, c₁) :: recPs ((m₂, c₂) :: qs)
    else if m₂ < m₁ then (m₂, c₂) :: polyAddStep m₁ c₁ ps recPs qs
    else
      let c := (c₁ + c₂) % 103
      if c == 0 then recPs qs
      else (m₁, c) :: recPs qs

/-- Structurally recursive linear-time merge-add modulo `103` (zero `Nat` fuel overhead). -/
def polyAddPure : Poly103 → Poly103 → Poly103
  | [], q => q
  | (m₁, c₁) :: ps, q => polyAddStep m₁ c₁ ps (polyAddPure ps) q

/-- Pairwise merge step using `polyAddPure`. -/
def mergePairsPure : List Poly103 → List Poly103
  | [] => []
  | [p] => [p]
  | p :: q :: rest => polyAddPure p q :: mergePairsPure rest

/-- Fuel-indexed balanced binary-tree merge-sum using `polyAddPure`. -/
def polySumPureFuel : Nat → List Poly103 → Poly103
  | 0, ps => ps.foldl polyAddPure []
  | _ + 1, [] => []
  | _ + 1, [p] => p
  | fuel + 1, ps => polySumPureFuel fuel (mergePairsPure ps)

/-- Balanced binary-tree sum of sparse polynomials using `polyAddPure`. -/
def polySumPure (ps : List Poly103) : Poly103 :=
  polySumPureFuel ps.length ps

/-- Adaptive balanced sparse multiplication modulo `103` using `polySumPure`. -/
def polyMulAutoPure (f g : Poly103) : Poly103 :=
  if f.length ≤ g.length then
    polySumPure (f.map fun (m, c) => polyMulTerm103 m c g)
  else
    polySumPure (g.map fun (m, c) => polyMulTerm103 m c f)

/-- Direct balanced sparse linear combination `∑ g_i * f_i` using `polyAddPure`. -/
def sumMulDagPure (fs gs : List Poly103) : Poly103 :=
  polySumPure (List.zipWith polyMulAutoPure fs gs)

/-- Check length equality and nibble bounds (`fs ≤ 4`, `gs ≤ 11`) without summing. -/
def checkNibbles103 (fs gs : List Poly103) : Bool :=
  (fs.length == gs.length) &&
  (fs.all fun f => allNibblesLe f 4) &&
  (gs.all fun g => allNibblesLe g 11)

/-- Extract the `k`-th slice of size `chunkSz` from a list. -/
def sliceChunk {α : Type _} (chunkSz k : Nat) (xs : List α) : List α :=
  (xs.drop (k * chunkSz)).take chunkSz

/-- Inductive proof witness that `partials` covers `fs, gs` in chunks of `chunkSz` starting at `k`. -/
inductive ChunkSumsOk (chunkSz : Nat) (fs gs : List Poly103) : Nat → List Poly103 → Prop where
  | nil (k : Nat) (hlen : fs.length ≤ k * chunkSz) : ChunkSumsOk chunkSz fs gs k []
  | cons (k : Nat) (p : Poly103) (ps : List Poly103)
      (hp : (sumMulDagPure (sliceChunk chunkSz k fs) (sliceChunk chunkSz k gs) == p) = true)
      (hrest : ChunkSumsOk chunkSz fs gs (k + 1) ps) :
      ChunkSumsOk chunkSz fs gs k (p :: ps)

end PermSlices.N3F103DagCore
