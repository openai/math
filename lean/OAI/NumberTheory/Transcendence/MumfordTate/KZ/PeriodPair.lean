module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Period
public import OAI.NumberTheory.Transcendence.Geo.Betti.Wrapper

/-!
# The pairing defining a period number
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Cell

open CategoryTheory AlgebraicGeometry

variable {K : Type} [Field K] [HBFinite]

section

variable {S : Scheme.{0}} {X Y : Cell (SFT S)} {s : S.pt ℂ} {i : ℤ}
variable (φ : X.HB s ℚ i →ₗ[ℚ] ℚ)

def complexDual : X.HB s ℂ i →ₗ[ℂ] ℂ :=
  (X.isBaseChange_castB s i ℚ ℂ).lift (Algebra.linearMap ℚ ℂ ∘ₗ φ)

lemma complexDual_cast (x : X.HB s ℚ i) :
    complexDual φ (X.castB s i ℚ ℂ x) = φ x := by
  rw [complexDual, IsBaseChange.lift_eq, LinearMap.comp_apply]
  simp

lemma complexDual_eq {ψ : X.HB s ℂ i →ₗ[ℂ] ℂ}
    (h : ∀ x, ψ (X.castB s i ℚ ℂ x) = φ x) :
    complexDual φ = ψ :=
  (X.isBaseChange_castB s i ℚ ℂ).algHom_ext _ _ (fun x => by rw [complexDual_cast, h])

lemma complexDual_comp_pullB (f : X ⟶ Y) :
    complexDual (φ ∘ₗ pullB s ℚ i f) = complexDual φ ∘ₗ pullB s ℂ i f := by
  refine complexDual_eq _ (fun y => ?_)
  have h : pullB s ℂ i f (Y.castB s i ℚ ℂ y) =
      X.castB s i ℚ ℂ (pullB s ℚ i f y) := by
    simp only [castB_apply, pullB, postS_pullS]
  rw [LinearMap.comp_apply, h, complexDual_cast]; rfl

end

variable (X : Cell (SchFT K)) (s : K →+* ℂ) (i : ℤ)

/-- Pair a de Rham class and a rational Betti functional. -/
def periodPair (x : X.HD i) (φ : X.HB (Sp.pt s) ℚ i →ₗ[ℚ] ℚ) : ℂ :=
  complexDual φ (X.period s i x)

variable {X s i}

/-- Given naturality. Only the pullback relation in Betti is needed. -/
lemma periodPair_pull {Y : Cell (SchFT K)}
    (f : X ⟶ Y) (φ : X.HB (Sp.pt s) ℚ i →ₗ[ℚ] ℚ)
    {x : X.HD i} {y : Y.HD i}
    (h : X.period s i x = pullB (Sp.pt s) ℂ i f (Y.period s i y)) :
    X.periodPair s i x φ =
      Y.periodPair s i y (φ ∘ₗ pullB (Sp.pt s) ℚ i f) := by
  rw [periodPair, periodPair, h, complexDual_comp_pullB]
  rfl

namespace Frames

variable {n : Type} [Fintype n] [DecidableEq n] [PeriodBC] (r : X.Frames s i n)
variable (x : X.HD i) (φ : X.HB (Sp.pt s) ℚ i →ₗ[ℚ] ℚ)

lemma periodPair_d (b : n) :
    X.periodPair s i (r.d b) φ =
      ∑ a, (φ (r.b a) : ℂ) * r.period⁻¹ a b := by
  rw [periodPair, r.period_d, map_sum]
  simp_rw [map_smul, bc, complexDual_cast, smul_eq_mul]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm ..)

lemma periodPair_eq :
    X.periodPair s i x φ =
      ∑ b, s (r.d.repr x b) * (∑ a, (φ (r.b a) : ℂ) * r.period⁻¹ a b) := by
  rw [periodPair, r.period_repr, map_sum]
  simp_rw [map_smul, smul_eq_mul, ← periodPair_d]
  rfl

lemma periodPair_coord (a b : n) :
    X.periodPair s i (r.d b) (r.b.coord a) = r.period⁻¹ a b := by
  rw [periodPair_d]
  simp [Module.Basis.coord_apply, Finsupp.single_apply, apply_ite]

end Frames

end OAI.NumberTheory.Transcendence.Cell
