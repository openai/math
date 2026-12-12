module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.TaylorBasics
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.Algebra
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Change of ground ring and of scaling

Naturality of scaled series and the arithmetic step.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet

open MarkedSystems PowerSeries

variable {A G R S : Type} [CommRing A] [Group G] [CommRing R] [CommRing S]
variable (D : PuncturedLineData A) (F : Torsor D.B G)

theorem slide_map (x : F →+* R) (δ : R) (φ : R →+* S) :
    (map φ).comp (slide D F x δ) = slide D F (φ.comp x) (φ δ) := by
  apply IsSlide.eq_slide
  constructor
  · intro t
    simp only [RingHom.comp_apply]
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      constant_slide]
  · simp [slide_origin]
  · simp [slide_coord]

theorem cut_map (σ : qbar →+* R) (x : F →+* R) (δ : R) (φ : R →+* S) (v) :
    map φ (cut D F σ x δ v) = cut D F (φ.comp σ) (φ.comp x) (φ δ) v := by
  rw [cut, cut, price_map, ← slide_map]
  have h : (map φ).comp (C.comp σ) = C.comp (φ.comp σ) := by ext; simp
  rw [h]
  rfl

variable {U : Type} [DecidableEq U]

omit [Group G] in
theorem Parts.row_map {I : Type} [Fintype G] (f : Parts G I) (ρ : G → Equiv.Perm U)
    {x : I → R} {y : I → S} (φ : R →+* S) (h : ∀ i, φ (x i) = y i) :
    (f.row ρ x).map φ = f.row ρ y := by ext; simp [row, apply_ite φ, h]

omit [Group G] in
theorem Parts.col_map {I : Type} [Fintype G] (f : Parts G I) (ρ : G → Equiv.Perm U)
    {x : I → R} {y : I → S} (φ : R →+* S) (h : ∀ i, φ (x i) = y i) :
    (f.col ρ x).map φ = f.col ρ y := by ext; simp [col, apply_ite φ, h]

theorem gate_map {V : Type} [Fintype U] [Fintype V] [DecidableEq V]
    (d m : ℕ) (δ : R) (a : Matrix V U R⟦X⟧) (b : Matrix U V R⟦X⟧) (φ : R →+* S) :
    (Lift.gate d m δ a b).map φ =
      Lift.gate d m (φ δ) (a.map <| map φ) (b.map <| map φ) := by
  exact (Lift.gate_map ..).symm

theorem step_map [Fintype G] [Fintype U] (f : Kit D F) (σ : qbar →+* R)
    (ρ : G → Equiv.Perm U) (p q : F →+* R) (normalize : Bool) (d m : ℕ) (φ : R →+* S) :
    (step D F f σ ρ p q normalize d m).map φ =
      step D F f (φ.comp σ) ρ (φ.comp p) (φ.comp q) normalize d m := by
  unfold step
  rw [gate_map, f.col_map _ _ (cut_map D F σ _ _ φ), f.row_map _ _ (cut_map D F σ _ _ φ)]
  simp [apply_ite φ]

/-! ## Reading each coefficient as a fixed regular function -/

-- As Curves Taylor UltraDisk.rescale_C0 (and others).
private lemma rc (s a : R) : rescale s (C a) = C a := by
  ext i
  by_cases h : i = 0 <;> simp [coeff_rescale, coeff_C, h]

-- Compare UltraDisk.rescale_id.
theorem slide_rescale (x : F →+* R) (δ : R) :
    slide D F x δ = (rescale δ).comp (slide D F x 1) := by
  symm
  apply IsSlide.eq_slide
  constructor
  · intro t
    rw [RingHom.comp_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero,
      one_mul, coeff_zero_eq_constantCoeff_apply, constant_slide]
  · simp [slide_origin, rc]
  · simp [slide_coord, rc, rescale_X]

theorem slide_coeff (x : F →+* R) (δ : R) (t : F) (n : ℕ) :
    coeff n (slide D F x δ t) = δ^n * x (coeff n (slide D F (.id _) 1 t)) := by
  have e := slide_map D F (.id _) 1 x
  rw [RingHom.comp_id, map_one] at e
  rw [slide_rescale, ← e, RingHom.comp_apply, RingHom.comp_apply, coeff_rescale, coeff_map]

theorem cut_coeff (σ : qbar →+* R) (x : F →+* R) (δ : R)
    (v : List (qbar × F)) (n : ℕ) :
    coeff n (cut D F σ x δ v) =
      δ^n * price σ x (v.map fun (c,t) => (c, coeff n (slide D F (.id _) 1 t))) := by
  unfold cut price
  induction v with
  | nil => simp
  | cons p v ih =>
    simp only [List.map_cons, List.sum_cons, map_add, ih]
    rw [RingHom.comp_apply, coeff_C_mul, slide_coeff D F x δ]
    ring

theorem ScaleCut.of_prerequisites : ScaleCut := @cut_coeff

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet
