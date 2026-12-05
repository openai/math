module
public import OAI.Yamabe.Localization.QuaternionOffsets
public import OAI.Yamabe.Monopole.SpinGauge
public import OAI.Yamabe.Monopole.TorusCartan
public import OAI.Yamabe.Monopole.OrbitLift
public import OAI.Yamabe.Monopole.ChiralAction
public import OAI.Yamabe.Monopole.SpinLie
public import OAI.Yamabe.Manifolds.Lie.GeneralLinear
public import OAI.Yamabe.Monopole.DualityComponentsDefs
public import OAI.Yamabe.Monopole.SpinGaugeDuality
public import OAI.Yamabe.Monopole.OrbitDistancesDef
public import OAI.Yamabe.Monopole.CalibrationConditions
public import OAI.Yamabe.Monopole.SpinGaugeLie
import OAI.Yamabe.Monopole.AlmostKahlerAdapted
import OAI.Yamabe.Monopole.AlmostKahlerTorsion
import OAI.Yamabe.Monopole.GaugeAdjointIdentities
import OAI.Yamabe.Monopole.DualityComponents

namespace OAI

/-!
# Sheet symmetry

This is not a constant central gauge. It's well defined, in the presence
of our AK structure, because it centralizes split transitions preserving
the AK axis up to sign.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace Yamabe.Localization.InitialSolution.Canonical

open Monopole

/-- Deck gauge in an adapted frame. -/
def deck₀ : SpinGaugeGroup := SpinGaugeGroup.gauge (GaugeGroup.proj sheet)

lemma rot_deck₀ : SpinGaugeGroup.rot deck₀ = 1 := by
  rw [deck₀, SpinGaugeGroup.rot_gauge]

/-- Reduction to the `Pin` generators. -/
lemma pin_generated (P : Spin4 → Prop)
    (phase : ∀ z q, P (Sp1.diag z, q))
    (jrot : P (Sp1.j, 1))
    (mul : ∀ {s t}, P s → P t → P (s * t))
    {s} (hs : s.1.Pin2) : P s := by
  rcases s with ⟨p, q⟩
  rcases (Sp1.pin2_iff p).mp hs with ⟨z, rfl⟩ | ⟨z, rfl⟩
  · exact phase z q
  · rw [show (Sp1.diag z * Sp1.j, q) =
            (Sp1.diag z, q) * (Sp1.j, 1) by simp]
    exact mul (phase z q) jrot

/-- The sheet element commutes with the image of `Pin`. -/
theorem commute_deck₀ {s : Spin4} (hs : s.1.Pin2) :
    Commute (SpinGaugeGroup.split (Spin4.rot s)) deck₀ := by
  have reduce (s : Spin4)
      (h : Commute (GaugeGroup.proj (CoveringGaugeGroup.mk (fun _ => s.1) 1)) (GaugeGroup.proj sheet)) :
      Commute (SpinGaugeGroup.split (Spin4.rot s)) deck₀ := by
    rw [SpinGaugeGroup.split_rot, ← SpinGaugeGroup.spin_mul_gauge, deck₀]
    exact (SpinGaugeGroup.commute _ _).mul_left (h.map SpinGaugeGroup.gauge)
  refine pin_generated (fun s => Commute (SpinGaugeGroup.split (Spin4.rot s)) deck₀)
    ?_ ?_ ?_ hs
  · intro z q
    apply reduce
    apply Commute.map
    apply CoveringGaugeGroup.ext
    · intro n; simpa using diag_mul_sheet n z
    · simp
  · apply reduce
    let d := CoveringGaugeGroup.mk (fun _ => Sp1.j) 1
    have h : d * sheet = sheet * d * GaugeGroup.k2 := by
      apply CoveringGaugeGroup.ext
      · intro n
        simp only [map_mul, d, GaugeGroup.k2, CoveringGaugeGroup.pr_mk]
        rw [j_mul_sheet]
        fin_cases n <;> simp
      · simp [d, GaugeGroup.k2]
    change GaugeGroup.proj d * GaugeGroup.proj sheet = _
    rw [← map_mul, h, map_mul, GaugeGroup.proj_k2, mul_one, map_mul]
  · intro s t hs ht
    rw [map_mul, map_mul]
    exact hs.mul_left ht

end Yamabe.Localization.InitialSolution.Canonical

end
end OAI

namespace OAI

/-!
# The `Pin`-invariant regular spinor

For the gauge-compensated diagonal action, i.e. the splitting
SO(4) → combined spin and gauge group. Regularity here names the principal calibration orbit.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8
@[expose] public noncomputable section

namespace Yamabe.Localization.InitialSolution.Canonical

open Monopole Manifolds
open Monopole.CalibratedOrbit (regularOrbit)
open scoped Yamabe.NormedInstances

/-- Spinor of canonical solution, in an adapted frame. -/
def v₀ : Spinor := Spinor.gaugeLift offset regularOrbit.v

lemma apply_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g h : E ≃L[ℝ] E) (v : E) :
    (g * h) v = g (h v) := rfl

theorem v₀_mem : v₀ ∈ regularOrbit.orbit := regularOrbit.mem_orbit.mpr ⟨_, rfl⟩

theorem dReg_v₀ : Spinor.distRegularOrbit v₀ = 0 := Metric.infDist_zero_of_mem v₀_mem

/-- Under spin `s`, the gauged offset conjugates a compensating element `g`
to inverse diagonal. -/
private lemma pos_of_offset {s : Spin4} (g : CoveringGaugeGroup)
    (h : Spinor.spin s.1 regularOrbit.v = Spinor.gaugeLift g regularOrbit.v)
    (hc : CoveringGaugeGroup.mk (fun _ => s.1) 1 * offset = offset * g⁻¹) :
    SpinGaugeGroup.pos (SpinGaugeGroup.split (Spin4.rot s)) v₀ = v₀ := by
  rw [SpinGaugeGroup.split_rot, SpinGaugeGroup.pos_proj_apply, Spinor.gauge_proj, v₀,
    ← Spinor.gaugeLift_spin, ← Spinor.gaugeLift_spin, h]
  rw [← apply_mul, ← map_mul, hc,
    ← apply_mul, ← map_mul]
  rw [mul_assoc, inv_mul_cancel, mul_one]

theorem pos_v₀ {s : Spin4} (hs : s.1.Pin2) :
    SpinGaugeGroup.pos (SpinGaugeGroup.split (Spin4.rot s)) v₀ = v₀ := by
  refine pin_generated (fun s => SpinGaugeGroup.pos (SpinGaugeGroup.split (Spin4.rot s)) v₀ = v₀)
    ?_ ?_ ?_ hs
  · intro z q
    apply pos_of_offset (regularOrbit.phaseLift z)
    · rw [Spinor.spin_diag, regularOrbit.phase_v]
    · apply CoveringGaugeGroup.ext
      · intro n; simpa [CalibratedOrbit.phaseLift] using diag_mul_offset n z
      · simp [CalibratedOrbit.phaseLift]
  · apply pos_of_offset regularOrbit.jLift
    · rw [Spinor.spin_j, regularOrbit.j_v]; rfl
    · apply CoveringGaugeGroup.ext
      · intro n; simpa [CalibratedOrbit.jLift] using j_mul_offset n
      · simp [CalibratedOrbit.jLift]
  · intro s t hs ht
    rw [map_mul, map_mul, map_mul, apply_mul, ht, hs]

private lemma infinitesimal_fixed
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (x : E →L[ℝ] E) (v : E)
    (h : ∀ t : ℝ, Lie.exp (E ≃L[ℝ] E) (t • x) v = v) :
    x v = 0 := by
  have he : (fun t : ℝ => NormedSpace.exp (t • x) v) = fun _ => v := by
    funext t
    rw [← Lie.exp_gl]
    exact h t
  have hd := (hasDerivAt_exp_smul_const x (0 : ℝ)).clm_apply (hasDerivAt_const _ v)
  rw [he] at hd
  simpa using hd.unique (hasDerivAt_const _ v)

theorem dLie_v₀ (ξ : Lie SO4) (a : ℝ)
    (h : SO4.posProj ξ = a • ImaginaryQuaternion.Z) :
    ((SpinGaugeGroup.pos.comp SpinGaugeGroup.split).dLie ξ : Spinor →L[ℝ] Spinor) v₀ = 0 := by
  apply infinitesimal_fixed
  intro t
  rw [← map_smul, ← SmoothGroupHom.map_exp, SO4.exp_def]
  apply pos_v₀
  change Sp1.Pin2 (Sp1.exp (t • SO4.posProj ξ))
  rw [h, smul_smul, ← Sp1.diag_exp]
  exact (Sp1.pin2_iff _).mpr (.inl ⟨_, rfl⟩)

end Yamabe.Localization.InitialSolution.Canonical

end
end OAI

namespace OAI

/-!
# Canonical objects on twisted almost-Kähler fibers
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8
@[expose] public noncomputable section

namespace Yamabe.Localization.InitialSolution.Canonical
open Monopole Manifolds
open Monopole.CalibratedOrbit (regularOrbit)
open scoped Yamabe.NormedInstances

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (a : TwistedAlmostKahler E) (θ : E →L[ℝ] E4)

/-- Canonical spinor on a fiber. -/
def spinor : Spinor := SpinGaugeGroup.pos (a.lift θ) v₀

/-- Canonical sheet symmetry on a fiber. -/
def deck : SpinGaugeGroup := a.lift θ * deck₀ * (a.lift θ)⁻¹

lemma dReg_spinor : a.distRegularOrbit θ (spinor a θ) = 0 := by
  rw [TwistedAlmostKahler.distRegularOrbit, spinor, ← apply_mul, ← map_mul, inv_mul_cancel, map_one]
  exact dReg_v₀

lemma rot_deck : SpinGaugeGroup.rot (deck a θ) = 1 := by
  rw [deck, map_mul, map_mul, rot_deck₀, mul_one, map_inv, mul_inv_cancel]

variable {a θ} {r : SO4}

private lemma lift_factor (h : a.Regular θ) (hr : a.Adapted θ r) :
    ∃ s : Spin4, s.1.Pin2 ∧
      a.lift θ = SpinGaugeGroup.split r * SpinGaugeGroup.split (Spin4.rot s) := by
  obtain ⟨s, hs⟩ := Spin4.surjective_coverHom (r⁻¹ * a.adapt θ)
  refine ⟨s, (h.adapted_iff h.adapted s hs).mp hr, ?_⟩
  change Spin4.rot s = _ at hs
  rw [TwistedAlmostKahler.lift, ← map_mul, hs, mul_inv_cancel_left]

lemma spinor_eq (h : a.Regular θ) (hr : a.Adapted θ r) :
    spinor a θ = SpinGaugeGroup.pos (SpinGaugeGroup.split r) v₀ := by
  obtain ⟨s, hs, he⟩ := lift_factor h hr
  rw [spinor, he, map_mul, apply_mul, pos_v₀ hs]

lemma spinor_in_frame (h : a.Regular θ) (hr : a.Adapted θ r) :
    SpinGaugeGroup.pos (SpinGaugeGroup.split r)⁻¹ (spinor a θ) = v₀ := by
  rw [spinor_eq h hr, ← apply_mul, ← map_mul, inv_mul_cancel, map_one]
  rfl

lemma deck_eq (h : a.Regular θ) (hr : a.Adapted θ r) :
    deck a θ = SpinGaugeGroup.split r * deck₀ * (SpinGaugeGroup.split r)⁻¹ := by
  obtain ⟨s, hs, he⟩ := lift_factor h hr
  rw [deck, he, mul_assoc _ _ deck₀, (commute_deck₀ hs).eq]
  simp only [mul_inv_rev, mul_assoc, mul_inv_cancel_left]

end

lemma pr_grade (i : Fin 3) : GaugeAlgebra.pr i regularOrbit.grade = ImaginaryQuaternion.Z := by
  ext n
  fin_cases i <;> simp [CalibratedOrbit.grade, ImaginaryQuaternion.Z]

lemma last_grade : GaugeAlgebra.last regularOrbit.grade = 0 := by
  rw [GaugeAlgebra.last_def]
  simp [CalibratedOrbit.grade]

/-- The gauge-adjoint projection of split. -/
def diagonal : SO4 →G AdjointGaugeGroup := SpinGaugeGroup.adj.comp SpinGaugeGroup.split

lemma diagonal_dLie (ξ : Manifolds.Lie SO4) {a : ℝ}
    (hp : SO4.posProj ξ = a • ImaginaryQuaternion.Z) :
    diagonal.dLie ξ = a • regularOrbit.grade := by
  rw [diagonal, SmoothGroupHom.dLie_comp, ContinuousLinearMap.comp_apply, SpinGaugeGroup.dLie_split,
    SpinGaugeGroup.dLie_adj]
  change GaugeAlgebra.mk (fun _ => SO4.posProj ξ) 0 = _
  apply GaugeAlgebra.ext_pr
  · intro i; rw [GaugeAlgebra.pr_mk, hp, map_smul, pr_grade]
  · rw [GaugeAlgebra.last_mk, map_smul, last_grade, smul_zero]

lemma ad_offset_grade : CoveringGaugeGroup.ad offset regularOrbit.grade = -regularOrbit.grade := by
  apply GaugeAlgebra.ext_pr
  · intro i
    rw [CoveringGaugeGroup.pr_ad, map_neg, pr_grade, Sp1.ad_eq_iff,
      map_neg, ← Sp1.coe_i, ← Sp1.coe_neg,
      ← Sp1.coe_mul, ← Sp1.coe_mul, offset_mul_i]
  · rw [CoveringGaugeGroup.last_ad, map_neg, last_grade, neg_zero]

lemma prescription_v₀ {k : Calibration.Coefficients} (hk : k.CalibrationConditions) (t h : ℝ) :
    k.prescription t h v₀ = DualityComponents.single 0 (-regularOrbit.grade) := by
  rw [v₀, hk.prescription_gaugeLift, hk.prescription_reg]
  apply DualityComponents.ext
  intro i
  rw [DualityComponents.mapG_coord, DualityComponents.single_apply, DualityComponents.single_apply]
  split
  · exact ad_offset_grade
  · exact map_zero _

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma sd_omega (F : Alternating E GaugeAlgebra 2) {e : E →L[ℝ] E4}
    (he : e.IsInvertible)
    (h : ∀ v, F v = (-TwistedAlmostKahler.omega e v / 2) • regularOrbit.grade) :
    DualityComponents.plusVia e F = DualityComponents.single 0 (-regularOrbit.grade) ∧ DualityComponents.minusVia e F = 0 := by
  have hcoord (v : Fin 2 → E4) : Alternating.pull e.inverse F v =
      (-TwistedAlmostKahler.omega (ContinuousLinearMap.id ℝ E4) v / 2) • regularOrbit.grade := by
    change F (e.inverse ∘ v) = _
    rw [h, TwistedAlmostKahler.omega_apply, TwistedAlmostKahler.omega_apply]
    simp [he.self_apply_inverse]
  have hdouble :
      (-1 / 2 : ℝ) • regularOrbit.grade + (-1 / 2 : ℝ) • regularOrbit.grade = -regularOrbit.grade := by
    rw [← add_smul]
    norm_num
  rw [DualityComponents.plusVia_apply, DualityComponents.minusVia_apply, DualityComponents.plus_apply, DualityComponents.minus_apply]
  simp only [hcoord, TwistedAlmostKahler.omega_apply]
  simp +decide
  rw [hdouble]
  constructor <;> apply DualityComponents.ext <;> intro i <;> fin_cases i <;> simp +decide

/-- Curvature on canonical solution: in an adapted frame, where positive-spin
curvature is known. -/
lemma sd_curvature [FiniteDimensional ℝ E]
    {θ : E →L[ℝ] E4} (hi : θ.IsInvertible)
    (r : SO4) (Ω : Alternating E (Manifolds.Lie SO4) 2) (F : Alternating E GaugeAlgebra 2)
    (hΩ : ∀ v,
      SO4.posProj (Lie.Ad SO4 r⁻¹ (Ω v)) =
        (-TwistedAlmostKahler.omega (TwistedAlmostKahler.inFrame θ r) v / 2) • ImaginaryQuaternion.Z)
    (hF : ∀ v, F v = diagonal.dLie (Ω v)) :
    SpinGaugeGroup.selfDual (SpinGaugeGroup.split r)⁻¹ (DualityComponents.plusVia θ F) = DualityComponents.single 0 (-regularOrbit.grade) ∧
    DualityComponents.minusVia θ F = 0 := by
  let g := SpinGaugeGroup.adGauge (SpinGaugeGroup.split r)⁻¹
  have hrot : ∀ v, Alternating.map g.toContinuousLinearMap F v =
      (-TwistedAlmostKahler.omega (TwistedAlmostKahler.inFrame θ r) v / 2) • regularOrbit.grade := by
    intro v
    have heq : g = Lie.Ad AdjointGaugeGroup (diagonal r⁻¹) := by
      unfold g diagonal
      rw [← map_inv SpinGaugeGroup.split]
      rfl
    change g (F v) = _
    rw [heq, hF, ← diagonal.dLie_Ad]
    exact diagonal_dLie _ (hΩ v)
  obtain ⟨hp, hm⟩ := sd_omega _ (TwistedAlmostKahler.inv_inFrame hi r) hrot
  constructor
  · rw [SpinGaugeGroup.selfDual_apply, map_inv, SpinGaugeGroup.rot_split, ← DualityComponents.plusVia_gauge]
    exact hp
  · apply (DualityComponents.rotMapAnti (r⁻¹, g)).injective
    rw [map_zero, ← DualityComponents.minusVia_gauge]
    exact hm

end
end Yamabe.Localization.InitialSolution.Canonical

end

end OAI
