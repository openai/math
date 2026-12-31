module

public import OAI.NumberTheory.Langlands.Profile.Interaction
public import OAI.Analysis.Langlands.ConvDef
import Mathlib.MeasureTheory.Group.Integral

/-! # Profile interaction formulas -/

public section

namespace OAI.NumberTheory.Langlands.Profile

open Analysis.Langlands

open _root_.MeasureTheory TimeGroup Set

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
  (A A' B B' : Profile G)

@[simp] theorem adjoint_adjoint : A.adjoint.adjoint = A := by
  ext z
  rw [adjoint_apply, adjoint_inv, ← mul_assoc, ← scale_mul, inv_mul_cancel, scale_one, one_mul]

theorem monotone_adjoint : Monotone (adjoint (G := G)) := by
  intro A B h z
  rw [adjoint_apply, adjoint_apply]
  exact mul_le_mul_of_nonneg_left (h _) (scale_pos _).le

theorem adjoint_add : (A + B).adjoint = A.adjoint + B.adjoint := by
  ext
  simp only [adjoint_apply, add_apply, mul_add]

theorem adjoint_smul (c : NNReal) : (c • A).adjoint = c • A.adjoint := by
  ext
  simp only [adjoint_apply, smul_apply]
  exact mul_left_comm ..

theorem support_adjoint : Function.support A.adjoint = Inv.inv ⁻¹' Function.support A := by
  ext
  simp [Function.mem_support, adjoint_apply, scale_ne_zero]

theorem tsupport_adjoint : tsupport A.adjoint = Inv.inv ⁻¹' tsupport A := by
  rw [tsupport, support_adjoint]
  exact (Homeomorph.inv _).preimage_closure _ |>.symm

variable [CompactSpace G]

theorem interaction_eq_mulConv :
    A.interaction B = mulConv (kappa G) A.adjoint B := by
  funext z
  unfold interaction mulConv
  conv_rhs => rw [← integral_inv_eq_self]
  simp only [adjoint_inv, inv_inv, mul_comm (scale _)]

/-- Removing half the weight in the first argument and adding half in the second. -/
theorem interaction_signals (z : TimeGroup G) :
    mulConv (kappa G) A.signal.check B.signal z =
      Real.exp (z.1.toAdd / 2) * A.interaction B z := by
  rw [mulConv, ← integral_inv_eq_self, interaction, ← integral_const_mul]
  congr 1
  funext a
  simp only [check_apply, inv_inv, signal_apply, Prod.fst_mul, toAdd_mul, scale, add_div,
    Real.exp_add]
  rw [show Real.exp a.1.toAdd = Real.exp (a.1.toAdd / 2) ^ 2 by
        rw [sq, ← Real.exp_add, add_halves]]
  ring

theorem integrable_interaction_row (z : TimeGroup G) :
    Integrable (fun a => A a * scale a * B (a * z)) (kappa G) :=
  ((A.isSignal.mul_continuous continuous_scale).mul
    (B.isSignal.comp_homeomorph (Homeomorph.mulRight z))).integrable

theorem interaction_nonneg (z : TimeGroup G) : 0 ≤ A.interaction B z :=
  integral_nonneg fun _ => mul_nonneg (mul_nonneg (A.nonneg _) (scale_pos _).le) (B.nonneg _)

theorem interaction_mono {A A' B B' : Profile G} (ha : A ≤ A') (hb : B ≤ B') :
    A.interaction B ≤ A'.interaction B' :=
  fun _ => integral_mono (integrable_interaction_row ..) (integrable_interaction_row ..) fun _ =>
    mul_le_mul (mul_le_mul_of_nonneg_right (ha _) (scale_pos _).le) (hb _)
      (B.nonneg _) (mul_nonneg (A'.nonneg _) (scale_pos _).le)

theorem interaction_add_left :
    (A + A').interaction B = A.interaction B + A'.interaction B := by
  funext z
  simp only [interaction, Pi.add_apply, Profile.add_apply, add_mul]
  exact integral_add (integrable_interaction_row ..) (integrable_interaction_row ..)

theorem interaction_add_right :
    A.interaction (B + B') = A.interaction B + A.interaction B' := by
  funext z
  simp only [interaction, Pi.add_apply, Profile.add_apply, mul_add]
  exact integral_add (integrable_interaction_row ..) (integrable_interaction_row ..)

/-- Symmetry after reversing and weighting. -/
theorem interaction_inv (z : TimeGroup G) :
    A.interaction B z⁻¹ = scale z * B.interaction A z := by
  rw [interaction, ← integral_mul_right_eq_self _ z, interaction, ← integral_const_mul]
  congr 1
  funext a
  rw [scale_mul, mul_inv_cancel_right]
  ring

theorem interaction_shift (z u : TimeGroup G) :
    (A.right z).interaction (B.right z) u =
      scale z * A.interaction B (z * u * z⁻¹) := by
  rw [interaction, ← integral_mul_right_eq_self _ z, interaction, ← integral_const_mul]
  congr 1
  funext a
  rw [scale_mul, right_apply, mul_inv_cancel_right, right_apply, mul_assoc a,
    mul_assoc a]
  ring

theorem interaction_eq_zero {z : TimeGroup G}
    (h : ∀ᵐ a ∂kappa G, A a = 0 ∨ B (a * z) = 0) :
    A.interaction B z = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [h] with a ha
  rcases ha with x | x <;> simp only [x, zero_mul, mul_zero, Pi.zero_apply]

open scoped Pointwise

theorem interaction_support :
    Function.support (A.interaction B) ⊆ (Function.support A)⁻¹ * Function.support B := by
  intro z hz
  by_contra h
  apply hz
  refine interaction_eq_zero _ _ (Filter.Eventually.of_forall fun a => ?_)
  by_contra! ha
  exact h ⟨a⁻¹, Set.inv_mem_inv.mpr ha.1, a * z, ha.2, inv_mul_cancel_left ..⟩

variable [T2Space G]

theorem tsupport_interaction :
    tsupport (A.interaction B) ⊆ (tsupport A)⁻¹ * tsupport B :=
  closure_minimal ((interaction_support A B).trans (mul_subset_mul
    (Set.inv_subset_inv.mpr subset_closure) subset_closure))
    (A.hasCompactSupport.inv.mul B.hasCompactSupport).isClosed

theorem hasCompactSupport_interaction : HasCompactSupport (A.interaction B) :=
  (A.hasCompactSupport.inv.mul B.hasCompactSupport).of_isClosed_subset
    (isClosed_tsupport _) (A.tsupport_interaction B)

theorem one_notMem_tsupport_interaction (h : Disjoint (tsupport A) (tsupport B)) :
    1 ∉ tsupport (A.interaction B) := by
  intro h₁
  obtain ⟨a, ha, b, hb, hab⟩ := A.tsupport_interaction B h₁
  exact Set.disjoint_left.mp h (Set.mem_inv.mp ha) ((inv_eq_of_mul_eq_one_right hab) ▸ hb)

end OAI.NumberTheory.Langlands.Profile
