module

public import OAI.NumberTheory.Transcendence.Arith.Artin.Galois
public import OAI.NumberTheory.Transcendence.Arith.Artin.Euler
public import Mathlib.Analysis.Meromorphic.NormalForm

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence


open Arith Local Set NumberField
open scoped Classical

namespace Artin

variable {K : IntermediateField ℚ ℂ} [NumberField K]
  (A : Artin qbar (GK K)) (S : Finset (FinPlace K))

/-- Local Euler factor, inverted. -/
def eulerDen (v : FinPlace K) (s : ℂ) : ℂ :=
  (A.localPoly v).eval₂ qbar.val.toRingHom ((v.asIdeal.absNorm : ℂ) ^ (-s))

/-- The meromorphic continuation in normal form. -/
structure IsComplexL (L : ℂ → ℂ) : Prop where
  nf : MeromorphicNFOn L univ
  euler : ∀ s : ℂ, 1 < s.re →
    HasProd (fun v => if v ∈ S then 1 else (A.eulerDen v s)⁻¹) (L s)

/-- Complex Artin L-function, omitting primes in S. -/
def complexL : ℂ → ℂ := Classical.epsilon (A.IsComplexL S)


variable (K)

/-- Field-by-field validation of the L-function definition. -/
structure ComplexAt : Prop where
  frob {ℓ : ℕ} [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ) :
    IsGeoFrobK K ι (arithFrobAt K ι)⁻¹
  poly (A : Artin qbar (GK K)) {ℓ : ℕ} [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ) (g : GK K) :
    IsGeoFrobK K ι g⁻¹ →
    ∃ hg, A.localPoly (finPlace K ι) = A.eulerWith (inertiaAt K ι) g hg
  rank (A : Artin qbar (GK K)) {ℓ : ℕ} [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ) :
    A.localRank (finPlace K ι) = Module.finrank qbar (A.invariants (decompAt K ι))
  spec (A : Artin qbar (GK K)) (S) (L) : A.IsComplexL S L ↔ L = A.complexL S
  ne (A : Artin qbar (GK K)) (S) (s : ℂ) : 1 < s.re → A.complexL S s ≠ 0
  den_ne (A : Artin qbar (GK K)) (v) (s : ℂ) : s.re ≠ 0 → A.eulerDen v s ≠ 0

/-- Existence, uniqueness, normalization, independence of choices. -/
class ComplexTheory : Prop where
  atField (K : IntermediateField ℚ ℂ) [NumberField K] : ComplexAt K

end Artin

end OAI.NumberTheory.Transcendence
