module

public import OAI.NumberTheory.Vojta.Unbounded.Four.Arithmetic
public import OAI.NumberTheory.Vojta.Unbounded.Four.MarkedDivisor
public import OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight.DivisorHeight

/-!
# Height interface for curves

In the radical comparison, `marks x ⊆ marks y ∪ D.support` compares the support of poles and
zeros of coordinate ratios. The fields must contain the evaluations of a finite set of
rational functions at the point; `res_mem` lets one reduce to evaluating given generators.

See `HeightMachine.lean` for the proof of this API.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Four

open OAI.NumberTheory.Transcendence.Arith Filter

class HeightMachine : Prop where

  divHt_nonneg {F : Type} [Field F] [Algebra K F] [IsCurve F] (P : Place F)
      {D : Divisor F} (hD : 0 ≤ D) :
    0 ≤ divHt P D

  divHt_lineDiv {F : Type} [Field F] [Algebra K F] [IsCurve F]
      {ι : Type} [Finite ι] [Nonempty ι] (x : ι → F) (hx : ∀ i, x i ≠ 0) :
    ∃ C, ∀ P : Place F, |divHt P (lineDiv x) - hgt (fun i => P.res (x i))| ≤ C

  divHt_poles {F : Type} [Field F] [Algebra K F] [IsCurve F] (x : F) :
    ∃ C, ∀ P : Place F, |divHt P (poles x) - height (P.res x)| ≤ C

  divHt_divs {F : Type} [Field F] [Algebra K F] [IsCurve F] (x : F) :
    ∃ C, ∀ P : Place F, |divHt P (divs x)| ≤ C

  divHt_equiv {F : Type} [Field F] [Algebra K F] [IsCurve F]
      (σ : F ≃ₐ[K] F) (j : Place F ≃ Place F)
      (hord : ∀ P x, (j P).ord x = P.ord (σ x))
      (hres : ∀ P x, (j P).res x = P.res (σ x))
      (D D' : Divisor F) (hD : ∀ P, D' P = D (j P)) :
    ∃ C, ∀ P : Place F, |divHt (j P) D - divHt P D'| ≤ C

  divHt_lower {F : Type} [Field F] [Algebra K F] [IsCurve F]
      {ι : Type} [Fintype ι] (D : ι → Divisor F) (c : ι → ℝ)
      (hD : 0 < ∑ i, c i * deg (D i)) :
    ∃ C, ∀ P : Place F, C ≤ ∑ i, c i * divHt P (D i)

  rad_compare {F : Type} [Field F] [Algebra K F] [IsCurve F]
      {ι κ : Type} [Finite ι] [Nonempty ι] [Finite κ] [Nonempty κ]
      (x : ι → F) (y : κ → F) (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0)
      (D : Divisor F) (hD : 0 ≤ D) (hs : marks x ⊆ marks y ∪ D.support) :
    ∃ (s : Finset F) (C : ℝ), ∀ᶠ P : Place F in cofinite, ∀ (E : Num) [NumberField E],
      (∀ z ∈ s, P.res z ∈ E) →
      rad E (fun i => P.res (x i)) ≤ rad E (fun i => P.res (y i)) + divHt P D + C

  rad_compare_save {F : Type} [Field F] [Algebra K F] [IsCurve F]
      {ι κ : Type} [Finite ι] [Nonempty ι] [Finite κ] [Nonempty κ]
      (x : ι → F) (y : κ → F) (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0)
      (D : Divisor F) (hD : 0 ≤ D) (hs : marks x ⊆ marks y ∪ D.support)
      (p : Nat.Primes) (z : F) (m : ℕ) (hm : 0 < m) (hz : poles z ≤ m • D) :
    ∃ (s : Finset F) (C : ℝ), ∀ᶠ P : Place F in cofinite, ∀ (E : Num) [NumberField E],
      (∀ a ∈ s, P.res a ∈ E) → ∀ M : ℝ,
      (∀ v : Emb K, v.base = some p → M ≤ Real.log (v.abv (P.res z))) →
      rad E (fun i => P.res (x i)) ≤ rad E (fun i => P.res (y i)) + divHt P D - M / m + C

  res_mem {F : Type} [Field F] [Algebra K F] [IsCurve F]
      (S : Set F) (hS : IntermediateField.adjoin K S = ⊤)
      (s : Finset F) :
    ∃ E₀ : Num, NumberField E₀ ∧
      ∀ᶠ P : Place F in cofinite, ∀ E ≥ E₀, (∀ x ∈ S, P.res x ∈ E) → ∀ x ∈ s, P.res x ∈ E

export HeightMachine (divHt_nonneg divHt_lineDiv divHt_poles divHt_divs divHt_equiv divHt_lower
  rad_compare rad_compare_save)

end OAI.NumberTheory.Vojta.Unbounded.Four
