module

public import OAI.Yamabe.Index.GaugeFactors
public import OAI.Yamabe.Index.RepeatedSummands
public import OAI.Yamabe.Monopole.SpinorTensor

namespace OAI

/-!
# Multiplicity two witnesses on matter

| gauge factor | J | K |
|-|-|-|
| A | i_B i_C swapD | j_C i_D |
| B | i_A i_C i_D | j_A |
| CD | i_A i_B i_D | j_A |

Here `J` is an involution, `K` an element of the lifted gauge group. Both
commute with that gauge factor, but they anti-commute with each other. Thus the
gauge representation on matter at each gauge factor is duplicated (both eigenspaces of J).
-/

set_option autoImplicit false

namespace Yamabe.Index.GaugeSign
open Monopole CoveringGaugeGroup
open scoped Quaternion

public noncomputable section

local notation "M" => Spinor →L[ℝ] Spinor

@[expose] def ρ : CoveringGaugeGroup →* M where
  toFun g := (Spinor.gaugeLift0 g).toContinuousLinearMap
  map_one' := by rw [map_one]; rfl
  map_mul' _ _ := by rw [map_mul]; rfl

lemma ρ_comm (g : CoveringGaugeGroup) (q : ℍ) : Commute (ρ g) (Spinor.scalar q) := by
  apply ContinuousLinearMap.ext; intro v
  change Spinor.gaugeLift0 g (Spinor.scalar q v) = Spinor.scalar q (Spinor.gaugeLift0 g v)
  rw [Spinor.scalar_def, Spinor.scalar_def, map_add, Spinor.gaugeLift0_smul,
    Spinor.gaugeLift0_smul, Spinor.gaugeLift0_j]

private def swap : Weight → Weight
  | .inl t => .inl t
  | .inr (a, b, d) => .inr (a, b, d.rev)

private lemma swap_swap (w : Weight) : swap (swap w) = w := by
  rcases w with t | ⟨a, b, d⟩ <;> simp [swap]

/-- Swaps the two charged components. -/
private def swapDoublet : M :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => Spinor.mk fun w => v (swap w)
      map_add' := by intros; ext : 1; simp
      map_smul' := by intros; ext : 1; simp }

private lemma swapDoublet_apply (v : Spinor) (w : Weight) : swapDoublet v w = v (swap w) :=
  Spinor.mk_apply _ _

private lemma swapDoublet_sq : swapDoublet * swapDoublet = 1 := by
  ext v w : 2
  simp [swapDoublet_apply, swap_swap]

private lemma swapDoublet_comm (q : ℍ) : Commute swapDoublet (Spinor.scalar q) := by
  apply ContinuousLinearMap.ext; intro v
  ext w : 1
  simp only [mul_apply_eq_comp, swapDoublet_apply, Spinor.scalar_def,
    Spinor.add_apply, Spinor.smul_apply, Spinor.j_apply]
  rcases w with ⟨a, b, c⟩ | ⟨a, b, d⟩ <;> rfl

private def invertCircle (g : CoveringGaugeGroup) : CoveringGaugeGroup :=
  CoveringGaugeGroup.mk (fun i => pr i g) (last g)⁻¹

private lemma intertwine (g : CoveringGaugeGroup) : swapDoublet * ρ g = ρ
    (invertCircle g) * swapDoublet := by
  ext v w : 2
  change swapDoublet (Spinor.gaugeLift0 g v) w = Spinor.gaugeLift0 (invertCircle g) (swapDoublet v) w
  rw [swapDoublet_apply]
  rcases w with ⟨a, b, c⟩ | ⟨a, b, d⟩
  · simp only [swap, invertCircle, Spinor.gaugeLift0_inl, pr_mk, swapDoublet_apply]
  · have h : Spinor.diagEntry (last g) d.rev = Spinor.diagEntry (last g)⁻¹ d := by
      simp only [Spinor.diagEntry, Circle.coe_inv_eq_conj]; fin_cases d <;> simp
    simp only [swap, invertCircle, Spinor.gaugeLift0_inr, pr_mk, swapDoublet_apply, last_mk, h]

private def k1 : CoveringGaugeGroup := CoveringGaugeGroup.mk ![-1, 1, -1] (-1)
private def k2 : CoveringGaugeGroup := CoveringGaugeGroup.mk ![1, -1, -1] 1
private def z : CoveringGaugeGroup := CoveringGaugeGroup.mk ![-1, -1, -1] 1

private lemma ρ_gaugeMatrix (g : CoveringGaugeGroup) : ρ g = Spinor.operator (Spinor.gaugeMatrix g) :=
  ContinuousLinearMap.ext fun v => Spinor.gaugeLift0_def g v

private lemma ρ_k1 : ρ k1 = 1 := by
  simp [ρ_gaugeMatrix, k1, Spinor.gaugeMatrix_apply, Spinor.four_k1]

private lemma ρ_k2 : ρ k2 = 1 := by
  simp [ρ_gaugeMatrix, k2, Spinor.gaugeMatrix_apply, Spinor.four_k2]

private lemma ρ_z : ρ z = -1 := by
  simp [ρ_gaugeMatrix, z, Spinor.gaugeMatrix_apply, Spinor.four_z]

private def ci : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr (by simp)⟩

private lemma coe_ci : (ci : ℂ) = Complex.I := rfl

private def jq (i : Fin 3) : CoveringGaugeGroup :=
  CoveringGaugeGroup.mk (fun l => if i = l then 1 else Sp1.i) (if i = 0 then 1 else ci)

/-- Quaternionic-linear involution distinguishing the two copies at a gauge factor. -/
def J (i : Fin 3) : M :=
  ρ (jq i) * (if i = 0 then swapDoublet else 1)

/-- Gauge element interchanging the copies. -/
def K (i : Fin 3) : CoveringGaugeGroup :=
  if i = 0 then CoveringGaugeGroup.mk ![1, 1, Sp1.j] ci else CoveringGaugeGroup.mk ![Sp1.j, 1, 1] 1

lemma J_comm (i : Fin 3) (q : ℍ) : Commute (J i) (Spinor.scalar q) := by
  apply (ρ_comm _ _).mul_left
  split
  · exact swapDoublet_comm _
  · exact Commute.one_left _

private lemma swapDoublet_commute {g : CoveringGaugeGroup} (h : last g = 1) :
    Commute swapDoublet (ρ g) := by
  have hr : invertCircle g = g := CoveringGaugeGroup.ext (fun _ => rfl) (by simp [invertCircle, h])
  exact intertwine g |>.trans (by rw [hr])

lemma J_commute (i : Fin 3) (g : CoveringGaugeGroup) : Commute (J i) (ρ (nodeFactor i g)) := by
  have h : pr i (jq i) = 1 := by simp [jq]
  apply ((commute_nodeFactor h g).map ρ).mul_left
  split
  · subst i
    exact swapDoublet_commute (by simp [last_nodeFactor])
  · exact Commute.one_left _

lemma K_commute (i : Fin 3) (g : CoveringGaugeGroup) : Commute (K i) (nodeFactor i g) :=
  commute_nodeFactor (by fin_cases i <;> simp [K]) g

private lemma jq_sq (i : Fin 3) :
    jq i * jq i = ![k2, k1, k1 * k2] i := by
  have hi : Sp1.i * Sp1.i = -1 := by apply Sp1.ext_ab <;> simp [Sp1.a_mul, Sp1.b_mul]
  apply CoveringGaugeGroup.ext
  · intro l
    fin_cases i <;> fin_cases l <;> simp [jq, k1, k2, hi]
  · apply Circle.ext
    fin_cases i <;> simp [jq, k1, k2, coe_ci]

lemma J_sq (i : Fin 3) : J i * J i = 1 := by
  have h : ρ (jq i) * ρ (jq i) = 1 := by
    rw [← map_mul, jq_sq]
    fin_cases i <;> simp [ρ_k1, ρ_k2]
  unfold J
  split
  · subst i
    have hc := swapDoublet_commute (g := jq 0) (by simp [jq])
    rw [mul_assoc, hc.left_comm, swapDoublet_sq, mul_one, h]
  · rwa [mul_one]

private lemma anti (i : Fin 3) :
    K i * jq i = z * k2 * (if i = 0 then k1 else 1) *
      (jq i * (if i = 0 then invertCircle (K i) else K i)) := by
  apply CoveringGaugeGroup.ext
  · intro l
    fin_cases i <;> fin_cases l <;>
      simp [K, jq, k1, k2, z, invertCircle] <;>
      apply Sp1.ext_ab <;> simp [Sp1.a_mul, Sp1.b_mul]
  · apply Circle.ext
    fin_cases i <;> simp [K, jq, k1, k2, z, invertCircle, coe_ci]

lemma KJ (i : Fin 3) : ρ (K i) * J i = -(J i) * ρ (K i) := by
  unfold J
  rw [← mul_assoc, ← map_mul, anti, map_mul, map_mul, map_mul, ρ_z, ρ_k2]
  split
  · rw [ρ_k1, mul_one, mul_one, neg_one_mul, neg_mul, neg_mul, map_mul, mul_assoc,
      mul_assoc, intertwine]
  · simp

end
end Yamabe.Index.GaugeSign

end OAI
