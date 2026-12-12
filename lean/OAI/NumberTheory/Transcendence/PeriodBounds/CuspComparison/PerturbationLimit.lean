module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Displacement
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Perturbation
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.ShiftBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.ShearDetection
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Tensor
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Speed

/-! # Detecting a shear on the pad
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Arena MeasureTheory Filter
open scoped unitInterval NNReal Topology

variable [Digit]

open StateSpace Matrix

omit [Digit] in
@[simp] lemma det_tilt (s) : (tilt s).det = 1 := by
  simp [tilt]

omit [Digit] in
lemma tilt_limit : Tendsto tilt (𝓝 0) (𝓝 1) := by
  have : Continuous tilt := by
    apply continuous_matrix
    intro i j
    cases i <;> cases j <;> simp only [tilt, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.smul_apply] <;> fun_prop
  have := this.tendsto 0
  simpa [tilt] using this

variable {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}

lemma tilt_fixed [ActionFacts] (p : StateSpace A t (Unit ⊕ Unit)) :
    Tendsto (fun s => p.act (tilt s)) (𝓝 0) (𝓝 p) := by
  simpa only [act_one] using tpLeft (continuousAt_act (1,p) (by simp)) tilt_limit

lemma jolt_marker [MaxwellConstruction] [RMaxwellSpeedLaw] (s : ℝ) :
    jolt (marker A t) s ≤ t.width * |s| := by
  apply le_of_sq_le_sq _ (mul_nonneg t.width_nonneg (abs_nonneg _))
  apply (RMaxwell_shear_act_lower rmaxwell_marker localized_marker s).trans
  rw [mul_pow]
  have := Real.log_le_sub_one_of_pos (show 0 < 1 + ‖s‖^2 by positivity)
  simpa using mul_le_mul_of_nonneg_left this (sq_nonneg t.width)

private def pShift (s : ℝ) (n : ℕ) : Equiv.Perm (box Unit n × box Unit n) :=
  byKey (fun x => Equiv.addRight (roundOne s x))

variable [TensorLaw] [ShearOne] [CoreFacts]

private lemma readout [ActionFacts] [AmbientSpace.AmbientFacts]
    (x y : StateSpace A t Unit) {s : ℝ} (h : 0 ≤ s) (hs : s ≤ 1) :
    Tendsto (fun n => Hush.toll (x.rho n ⊠ y.rho n) (pShift s n))
      atTop (𝓝 (dist ((x.tensor y).act (tilt s)) (x.tensor y))) := by
  obtain ⟨K,hK⟩ := ShearOne.rounded_shear
  have b : BatchCode (tilt s) (roundedShear s) := ⟨K, hK h hs⟩
  have limit := (implement (by simp) b (x.tensor y)).dist (tendsto_rho (x.tensor y))
  refine limit.congr fun n => ?_
  rw [(AmbientSpace.isometry_embed _).dist_eq, rho_tensor]
  symm
  let r : box Unit n × box Unit n ≃ box (Unit ⊕ Unit) n :=
    (radial n).divide.toEquiv.symm
  apply Hush.toll_via (e := r) rfl
  intro p
  change _ = r (pShift s n (r.symm (r p)))
  rw [r.symm_apply_apply]

variable [ActionFacts] [AmbientSpace.AmbientFacts] [Arena.Laws]

lemma Meter.Laws.jolted {m : Meter A} {k toll} (L : Meter.Laws m k toll)
    {x : StateSpace A t Unit}
    {β F s : ℝ}
    (hβ : 0 ≤ β) (β1 : β < 1) (F0 : 0 ≤ F)
    (s0 : 0 < s) (s1 : s ≤ 1) (sF : Real.log (1 / s) ≤ F * k^β)
    (hk : 1 ≤ k)
    (big : (Digit.val:ℝ)^2 ≤ k^((1-β)/2))
    {C : ℝ} (quiet : ∀ᶠ n in atTop, m.Quiet t.u (x.rho n) (ask reQ) 2 C)
    {D : ℝ} (bd : dist (marker A t).val (AmbientSpace.step A t Unit 0) ≤ D) :
    t.width * √((1-β)/4) * √(Real.log k) ≤
      2 * (2 * C + Meter.Laws.static t + 8 + 32 * (3 + F)) + 8 * D +
      4 * jolt x s := by
  rw [one_div, Real.log_inv] at sF
  obtain ⟨d,δ,hδ,det⟩ := L.detect t hβ β1 F0 s0 s1 sF hk big
  apply ge_of_tendsto (tendsto_const_nhds.add
    ((readout (marker A t) x s0.le s1).const_mul 4))
  have pow : Tendsto (fun n : ℕ => ((Digit.val:ℝ)^n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt
      (by exact_mod_cast Digit.prime.one_lt))
  filter_upwards [quiet, eventually_ge_atTop d, pow.eventually (ge_mem_nhds hδ)] with n q hn p
  obtain ⟨err,e,g⟩ := ShearOne.round_carry s0.le s1 n
  apply (det (radial n) (Straddles.radial' hn) (x.rho n) (caps_restrict ..).lower C q
    (pShift s n) (fun x => err x)
    (fun x => by simpa using (e x).trans p) ?_).trans
  · set a := (radial (ι := Unit) n).step A t 0 ⊠ x.rho n
    set b := (marker A t).rho n ⊠ x.rho n
    have ab : dist a b ≤ D := by
      rw [dist_pack_right, dist_comm]
      exact (dist_step ..).trans bd
    have w := dist_triangle4 (run (pShift s n) a) (run (pShift s n) b) b a
    rw [dist_run, dist_comm b a] at w
    unfold Hush.toll
    linarith
  · rintro ⟨a,b⟩
    obtain ⟨r,eq⟩ := g a b
    refine ⟨r, ?_⟩
    change part () (b + roundOne s a) = part () b + (s * part () a +
      (Int.fract (s * coarse a ()) + err a : ℂ)) + _
    simp only [part, coarse]
    norm_cast
    linarith

variable {α : Type} {l : Filter α} {k : α → ℝ}
  {B : α → Arena} [∀ i, (B i).FlagInterpolation] [∀ i, (B i).Fold]
  [MaxwellConstruction] [RMaxwellSpeedLaw]

theorem Bright.tingling {m : ∀ i, Meter (B i)} {v}
    {x : ∀ i, StateSpace (B i) t Unit}
    (h : Bright l k m reQ v x)
    (qm : Season l k m) (tpos : 0 < t.width) :
    SmallPerturbations l k x := by
  have inf := Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp qm.grows)
  have ge := qm.grows.eventually (eventually_ge_atTop 1)
  have detect (β F : ℝ) (hb : 0 < β) (hb' : β < 1) (F0 : 0 ≤ F) :
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in l, ∀ s : ℝ, 0 < s → s ≤ 1 →
        Real.log (1 / s) ≤ F * (k i) ^ β →
        c * √(Real.log (k i)) ≤ jolt (x i) s := by
    obtain ⟨C,q⟩ := h.quiet 2
    obtain ⟨_,D,b⟩ := marker_bounds t.width
    let E := 2 * (2 * C + Meter.Laws.static t + 8 + 32 * (3 + F)) + 8 * D
    have bp : 0 < 1-β := by linarith
    let c := t.width * √((1-β)/4)
    have cp : 0 < c := by unfold c; positivity
    refine ⟨c/8, by positivity, ?_⟩
    have big := (tendsto_rpow_atTop (show 0 < (1-β)/2 from half_pos bp)).comp qm.grows
    filter_upwards [ge, qm.laws, q,
        big.eventually (eventually_ge_atTop ((Digit.val:ℝ)^2)),
        (inf.const_mul_atTop cp).eventually (eventually_ge_atTop (2 * E))]
      with i hk l qi bi hi s s0 s1 small
    obtain ⟨_,L⟩ := l
    have m : c * √(Real.log (k i)) ≤ E + 4 * jolt (x i) s :=
      L.jolted hb.le hb' F0 s0 s1 small hk bi qi (b le_rfl).2.2.2.1
    change 2 * E ≤ c * √(Real.log (k i)) at hi
    linarith
  refine ⟨fun _ => tilt_fixed, fun _ => jolt_marker, detect, ?_⟩
  intro β hb hb'
  obtain ⟨c,hc,g⟩ := detect β 1 hb hb' zero_le_one
  apply tendsto_atTop_mono' _ _ (inf.const_mul_atTop hc)
  filter_upwards [ge, g] with i hk hi
  have : 0 < k i := zero_lt_one.trans_le hk
  apply hi _ (Real.exp_pos _) (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (by positivity)))
  rw [one_div, Real.log_inv, Real.log_exp, neg_neg, one_mul]

end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
