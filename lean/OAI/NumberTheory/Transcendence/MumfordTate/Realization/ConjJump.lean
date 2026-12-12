module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Arch
import OAI.NumberTheory.Transcendence.Groups.RSys.Hom
import OAI.NumberTheory.Transcendence.Groups.RSys.Sandwich
import OAI.NumberTheory.Transcendence.Groups.RationalPoint
import OAI.NumberTheory.Transcendence.Groups.BotTwist

/-! # Jump at complex conjugation is rational -/

public section

namespace OAI.NumberTheory.Transcendence

namespace Groups.RSys

variable {K : IntermediateField ℚ ℂ} {I : Type*}

theorem tensorClosed_rationalGen (i : Gen K I) :
    Pred.TensorClosed (fun ⦃_⦄ _ _ X => IsRationalPoint ℚ (X.gen i)) where
  unit σ _ := by rw [unit_gen, twist_one]
  sum {_ _ _ _ _ _ _ _} hx hy σ hσ := by rw [sum_gen, twist_glSum, hx σ hσ, hy σ hσ]
  tens {_ _ _ _ _ _ _ _} hx hy σ hσ := by rw [tens_gen, twist_glTens, hx σ hσ, hy σ hσ]
  dual {_ _ _ _} hx σ hσ := by rw [dual_gen, twist_glDual, hx σ hσ]
  subquotient {_ _ _ _ _ _ _ _} hy h := by
    obtain ⟨L,R,he⟩ := h.exists_sandwich
    have hn : Op.Natural (fun X => (X.gen i).val) := ⟨fun hf => hf.gen_comm i⟩
    rw [isRationalPoint_gl_iff, he hn]
    intro σ hσ
    rw [twist_matrix_mul, twist_matrix_mul, isRationalPoint_gl_iff.mp hy σ hσ,
      isRationalPoint_matrix_iff_range.mpr ⟨L,rfl⟩ σ hσ,
      isRationalPoint_matrix_iff_range.mpr ⟨R,rfl⟩ σ hσ]

end Groups.RSys

namespace MumfordTate
open Groups AlgebraicGeometry

local notation "κ" => Complex.conjAe.toRingEquiv

class ConjJump : Prop where
  rat {k : Type} [Field k] {s : k →+* ℂ} {X : Cell (SchFT k)} {i : ℤ}
      {n : Type} [DecidableEq n] [Fintype n]
      (r : X.Frames s i n) (h : (κ).toRingHom.comp s = s) :
    IsRationalPoint ℚ (r.period⁻¹ * twist κ r.period)

variable [ConjJump] {K : IntermediateField ℚ ℂ} {n : Type} [DecidableEq n] [Fintype n]

theorem FrameRule.Geometric.conjJump {I : Type*} {R : FrameRule K I}
    {X : RSys K I n} (hx : R.Geometric X) (h : Fixes κ K) :
    IsRationalPoint ℚ (X.jump κ) := by
  refine RSys.Pred.generate_le ?_ (RSys.tensorClosed_rationalGen (.inr ⟨κ,h⟩)) _ _ _ _ hx
  rintro _ _ _ _ ⟨_,_,r,rfl⟩
  exact ConjJump.rat r (Subsingleton.elim ..)

/-- Over the rationals, the archimedean jump at complex conjugation
is rational. -/
theorem ArchGeometric.conjJump {X : RSys ⊥ HT n} (hx : ArchGeometric ⊥ X) :
    IsRationalPoint ℚ (X.jump κ) :=
  FrameRule.Geometric.conjJump hx (.bot κ)

end MumfordTate
end OAI.NumberTheory.Transcendence
