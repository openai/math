module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Daylot.DayPair
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Sight
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Cup.CupLeft
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.StencilCone

/-!
# Day pair stencil (arbitrary origin): full-face transport
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Lab Supply PIT ArithmeticShtukas.Galley

namespace PIT.Daylot

variable {σ : Type} (D : Daylot σ) (F : Face)

/-- Day stencil with appointed origin. -/
@[instance_reducible]
def fromAt (o : F → ℚ) : Stencil σ F :=
  { D.stencil F with origin := o }

variable [Fintype σ] (k : ℕ → ℕ) (o y : F → ℚ)

omit [Fintype σ] in
private theorem dirRay (i : F) :
    ((D.pair F k).fromAt F o).dir (.inr i) = Euler.axis i := by
  ext j
  change F.rays i j = _
  simp [Face.rays, Euler.axis_eq_single, Pi.single_apply]

theorem mat_pair (x : σ → ℚ) :
    ((D.pair F k).fromAt F o).mat (Sum.elim x y) =
      (D.stencil F).mat x + y := by
  rw [← Euler.map_axis_expansion _ (Sum.elim x y), Fintype.sum_sum_type,
    ← Euler.map_axis_expansion _ x]
  simp only [Stencil.mat_axis, dirRay, Sum.elim_inr, Euler.sum_smul_axis]
  rfl

theorem edge_pair :
    ((D.pair F k).fromAt F o).EdgeL (D.fromAt F (o + y)) y := by
  intro x
  rw [Stencil.label, mat_pair]
  change o + ((D.stencil F).mat x + y) = (o + y) + (D.stencil F).mat x
  rw [← add_assoc, add_right_comm]

variable {D F k}

theorem Ok.wash (ok : D.Ok F k) : Wash ((D.pair F k).fromAt F o) := by
  let s := (D.pair F k).fromAt F o
  have h : s.Full := by
    intro x
    exact ⟨Sum.elim 0 x, by dsimp only [s]; rw [mat_pair,map_zero,zero_add]⟩
  refine ⟨h.covers_iff.mpr ?_, h.enters_of_dir ?_⟩
  · have basis (i : F) : s.cone.NN (Euler.axis i) := by
      have e := h.mono_iff.mp le_rfl (.inr i)
      rw [dirRay D F k o, qr_axis] at e
      exact e
    intro x hx
    exact pos_of_nn_nhds (Filter.mem_of_superset (F.cone.isOpen.mem_nhds hx) (by
      intro y hy
      change s.cone.NN y
      rw [← Euler.sum_smul_axis y]
      exact NN.sum _ fun i _ => (basis i).smul (hy i).le))
  · intro i
    refine orthant_nn.mpr fun j => ?_
    have g := (ok.pair.sun i).nonneg j
    exact Rat.cast_nonneg.mpr g

end PIT.Daylot

end OAI.NumberTheory.Langlands.LatticeModifications
