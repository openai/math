module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Global
public import OAI.NumberTheory.Transcendence.CurvePeriods.RootI

/-!
# The Key sequence

We will have tests `B` at all marked places, and an invertible
high chart matrix `A` over ℂ at the distinguished embedding.
For the geometric systems we need, the engine will rule out
a Key sequence: variables can be substituted in the small boxes,
while maintaining separation for the integer (or rational) linear
forms on the high chart.

This way the engine need not reason about hyperplanes or
Plücker coordinates: there is one point per sample.

Conventions here and for interface purposes:

* Vectors are columns. `A` takes a point from its de Rham coordinates to
  Betti coordinates; so if we start with `P` (Betti → de Rham)
  for the *test* space, use `A = Pᵀ`.
* `K` a number field embedded in `qbar`. `topEmb` the induced embedding
  into ℂ. Choose a `RootI K` that maps to `Complex.I`.
* Tests `CurvePeriods.BasisSystem` over the completions. At infinity we can map
  to ℂ via the embedding inducing the place compatible with that root.
* We use natural exponential in rate bounds.
-/

@[expose] public section

noncomputable section

open NumberField Matrix Filter
open Real (exp)

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic

open CurvePeriods Arith

variable (K : Type) [Field K] [NumberField K]

def topEmb [Algebra K qbar] : K →+* ℂ :=
  (algebraMap qbar ℂ).comp (algebraMap K qbar)

def topPlace [Algebra K qbar] : InfinitePlace K := .mk (topEmb K)

variable {K} {S : Marks K} {n : Type} [Fintype n]

def testArch (B : BasisSystem S n) (i : RootI K) (w : InfinitePlace K) :
    Matrix n n ℂ := (B.matrix (S.inf w)).map (i.equiv w)

/-- Good sequence of samples: all tests have positive local
mean weight, and for all fixed nonzero rational rows we get
eventual separation in high coordinates, with a uniform exponential
constant (threshold can depend on the row).
The coarse bounds `size` are included for convenience. -/
structure KeySeq [Algebra K qbar] (B : BasisSystem S n) (A : Matrix n n ℂ) where
  dim : 0 < Fintype.card n
  κ : ℝ
  κ_pos : 0 < κ
  mean : ∀ v, κ * Fintype.card n ≤ ∑ j, B.wt v j
  w : ℕ → ℕ
  pos : ∀ t, 0 < w t
  large : Tendsto w atTop atTop
  x : ℕ → n → K
  C : ℝ
  C_pos : 0 < C
  size (t) (v : Place K) (j) : v.abv (x t j) ≤ exp (C * w t)
  integral (t) (v : Place K) (hv : v ∉ S) (j) : v.abv (x t j) ≤ 1
  small (t) (v : S) (j) : ‖(B.matrix v *ᵥ (algebraMap K _ ∘ x t)) j‖ ≤ exp (-B.wt v j * w t)
  separation : ∀ z : n → ℚ, z ≠ 0 → ∀ᶠ t in atTop,
    exp (-C * w t) ≤ ‖(algebraMap ℚ ℂ ∘ z) ⬝ᵥ (A *ᵥ (topEmb K ∘ x t))‖

lemma testArch_mulVec (B : BasisSystem S n) (i : RootI K) (w : InfinitePlace K)
    (x : n → K) :
    testArch B i w *ᵥ (i.embedding w ∘ x) =
      i.equiv w ∘ ((B.matrix (S.inf w)) *ᵥ (algebraMap K _ ∘ x)) := by
  funext j
  simp [testArch, mulVec, dotProduct, Function.comp_def]

lemma testArch_unit [DecidableEq n] (B : BasisSystem S n) (i : RootI K) (w : InfinitePlace K) :
    IsUnit (testArch B i w) :=
  (Matrix.linearIndependent_rows_iff_isUnit.mp (B.li (S.inf w))).map
    (i.equiv w).toRingHom.mapMatrix

variable [Algebra K qbar]

def Oriented (i : RootI K) : Prop := topEmb K i.val = Complex.I

lemma Oriented.embedding {i : RootI K} (h : Oriented i) :
    i.embedding (topPlace K) = topEmb K := i.embedding_mk _ h

omit [NumberField K] in
lemma Oriented.good_iff {i : RootI K} (h : Oriented i) (σ : qbar →+* ℂ) :
    RootI.Good σ ↔ σ (algebraMap K qbar i.val) = Complex.I := by
  have he : algebraMap K qbar i.val = RootI.QI := Subtype.ext h
  rw [he]
  rfl

namespace KeySeq

variable {B : BasisSystem S n} {A : Matrix n n ℂ} (Smp : KeySeq B A)

lemma smallArch (i : RootI K) (t : ℕ) (v : InfinitePlace K) (j : n) :
    ‖(testArch B i v *ᵥ (i.embedding v ∘ Smp.x t)) j‖ ≤
      exp (-B.wt (S.inf v) j * Smp.w t) := by
  rw [testArch_mulVec, Function.comp_apply, i.norm_equiv]
  exact Smp.small _ _ _

/-- Change coordinates by any rational matrix. -/
def changeHigh [DecidableEq n] (R : Matrix n n ℚ) (hR : IsUnit R) :
    KeySeq B (R.map (algebraMap ℚ ℂ) * A) :=
  { Smp with
    separation := by
      intro z hz
      have hn : z ᵥ* R ≠ 0 := by
        apply mt _ hz
        intro h
        calc z = (z ᵥ* R) ᵥ* (hR.unit⁻¹).val := by
                  rw [vecMul_vecMul, hR.mul_val_inv, vecMul_one]
             _ = 0 := by rw [h, zero_vecMul]
      filter_upwards [Smp.separation _ hn] with t ht
      rw [← mulVec_mulVec, dotProduct_mulVec]
      have he : (algebraMap ℚ ℂ ∘ z) ᵥ* R.map (algebraMap ℚ ℂ) =
          algebraMap ℚ ℂ ∘ (z ᵥ* R) := by
        ext
        simp [vecMul, dotProduct]
      rwa [he] }

end KeySeq

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic
