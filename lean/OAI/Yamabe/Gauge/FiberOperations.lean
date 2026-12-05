module

public import OAI.Yamabe.Monopole.ConfigurationBundles
import OAI.Yamabe.Monopole.SpinGaugeAdjoint
import OAI.Yamabe.Manifolds.Lie.Adjoint

namespace OAI

@[expose] public section
noncomputable section

namespace Yamabe.Gauge.SobolevGaugeGroup.MatrixModel
open Yamabe.Manifolds Yamabe.Monopole
open Filter Topology
open scoped Yamabe.NormedInstances

lemma tube_lemma {X T : Type*} [TopologicalSpace X] [TopologicalSpace T] [CompactSpace X]
    {P : T → X → Prop} {t : T} (h : ∀ x, ∀ᶠ p in 𝓝 (t, x), P p.1 p.2) :
    ∀ᶠ t in 𝓝 t, ∀ x, P t x :=
  (isCompact_univ.eventually_forall_of_forall_eventually (P := P)
      (fun x _ => h x)).mono fun _ ht x => ht x (Set.mem_univ _)

abbrev MatrixSpace := Spinor →L[ℝ] Spinor

abbrev matrix (g : SpinGaugeGroup) : MatrixSpace := SpinGaugeGroup.pos g

abbrev matrixAction : SpinGaugeGroup →G (MatrixSpace ≃L[ℝ] MatrixSpace) :=
  SpinGaugeGroup.pos.arrowGL SpinGaugeGroup.pos

structure ProjectionNeighborhood where
  W : Set MatrixSpace
  isOpen : IsOpen W
  mem (g : SpinGaugeGroup) (hg : SpinGaugeGroup.rot g = 1) : matrix g ∈ W
  stable (c : SpinGaugeGroup) {A : MatrixSpace} : A ∈ W → matrixAction c A ∈ W
  r : MatrixSpace → SpinGaugeGroup
  smooth : SmoothOn ⊤ r W
  rot (A : MatrixSpace) : SpinGaugeGroup.rot (r A) = 1
  left (g : SpinGaugeGroup) (hg : SpinGaugeGroup.rot g = 1) : r (matrix g) = g
  equivariant (c : SpinGaugeGroup) {A : MatrixSpace} : A ∈ W →
    r (matrixAction c A) = c * r A * c⁻¹

def expGA (v : GaugeAlgebra) : SpinGaugeGroup := Lie.exp SpinGaugeGroup (0, v)
def logGA (g : SpinGaugeGroup) : GaugeAlgebra := (Lie.log SpinGaugeGroup g).2

theorem smooth_expGA : Smooth ⊤ expGA :=
  (Lie.smooth_exp SpinGaugeGroup).comp (smooth_const.prodMk smooth_id)

theorem smoothAt_logGA : SmoothAt ⊤ logGA 1 :=
  (Lie.smoothAt_log SpinGaugeGroup).snd

theorem rot_expGA (v : GaugeAlgebra) : SpinGaugeGroup.rot (expGA v) = 1 := by
  rw [expGA, SpinGaugeGroup.rot.map_exp, SpinGaugeGroup.dLie_rot]
  exact Lie.exp_zero _

theorem logGA_expGA : ∀ᶠ v in 𝓝 0, logGA (expGA v) = v := by
  have h : Tendsto (fun v : GaugeAlgebra => ((0, v) : Lie SpinGaugeGroup)) (𝓝 0) (𝓝 0) :=
    (continuous_const.prodMk continuous_id).tendsto _
  exact (h.eventually (Lie.log_exp_ee SpinGaugeGroup)).mono fun _ hv => congrArg Prod.snd hv

theorem expGA_logGA :
    ∀ᶠ g in 𝓝 1, SpinGaugeGroup.rot g = 1 → expGA (logGA g) = g := by
  filter_upwards [Lie.exp_log_ee SpinGaugeGroup, SpinGaugeGroup.rot.map_log_ee] with g he hr hg
  rw [SpinGaugeGroup.dLie_rot, hg, Lie.log_one] at hr
  have hx : (0, logGA g) = Lie.log SpinGaugeGroup g := Prod.ext hr.symm rfl
  rw [expGA, hx, he]

theorem expGA_equivariant (c : SpinGaugeGroup) (v : GaugeAlgebra) :
    expGA (SpinGaugeGroup.adGauge c v) = c * expGA v * c⁻¹ := by
  have had : Lie.Ad SpinGaugeGroup c (0, v) = (0, SpinGaugeGroup.adGauge c v) := by
    rw [SpinGaugeGroup.lie_Ad]
    simp
  rw [expGA, ← had, Lie.exp_Ad]
  rfl

/-- Near zero, any frame change retains any prescribed smallness. -/
theorem adGauge_small {P : GaugeAlgebra → Prop} (h : ∀ᶠ v in 𝓝 0, P v) :
    ∀ᶠ v in 𝓝 0, ∀ c, P (SpinGaugeGroup.adGauge c v) := by
  have hc : Continuous (fun p : GaugeAlgebra × SpinGaugeGroup => SpinGaugeGroup.adGauge p.2 p.1) :=
    ((SpinGaugeGroup.adGauge.smooth.comp smooth_snd).cle_apply smooth_fst).continuous
  apply tube_lemma
  intro c
  exact (hc.tendsto' (0, c) 0 (map_zero _)).eventually h

theorem conj_small {P : SpinGaugeGroup → Prop} (h : ∀ᶠ g in 𝓝 1, P g) :
    ∀ᶠ g in 𝓝 1, ∀ c, P (c * g * c⁻¹) := by
  have hc : Continuous (fun p : SpinGaugeGroup × SpinGaugeGroup => p.2 * p.1 * p.2⁻¹) :=
    (continuous_snd.mul continuous_fst).mul continuous_snd.inv
  apply tube_lemma
  intro c
  exact (hc.tendsto' (1, c) 1 (by simp)).eventually h

theorem logGA_equivariant :
    ∀ᶠ g in 𝓝 1, SpinGaugeGroup.rot g = 1 →
      ∀ c, logGA (c * g * c⁻¹) = SpinGaugeGroup.adGauge c (logGA g) := by
  have hl : Tendsto logGA (𝓝 1) (𝓝 0) := by
    have h := smoothAt_logGA.continuousAt.tendsto
    rw [show logGA 1 = 0 by rw [logGA, Lie.log_one]; rfl] at h
    exact h
  filter_upwards [expGA_logGA, hl.eventually (adGauge_small logGA_expGA)]
    with g he he' hg c
  simpa only [expGA_equivariant, he hg] using he' c

theorem smooth_mat : Smooth ⊤ matrix :=
  SpinGaugeGroup.pos.smooth.cle_coe

end Yamabe.Gauge.SobolevGaugeGroup.MatrixModel

end

end

end OAI
