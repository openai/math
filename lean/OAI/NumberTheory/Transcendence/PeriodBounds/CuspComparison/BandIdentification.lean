module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.ActivationIdentity
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Core
import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.ShiftBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Ambient
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Crop
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.SmallOscillation
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.MomentRounding


noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Noon

open OAI.NumberTheory.Transcendence.Schanuel Circuit CAT ThetaGates Filter
open scoped UpperHalfPlane MatrixGroups Alphabet

open Arena StateSpace Topology

private def g (τ : ℍ) := scene Unit τ.toSL2R

private def c (τ : ℍ) : ℂ := (UpperHalfPlane.denom τ.toSL2R UpperHalfPlane.I)⁻¹

private lemma cn (τ : ℍ) : c τ ≠ 0 :=
  inv_ne_zero (UpperHalfPlane.denom_ne_zero _ UpperHalfPlane.I)

private lemma cc : Continuous c :=
  let h : Continuous (fun γ : SL(2,ℝ) => UpperHalfPlane.denom γ UpperHalfPlane.I) := by
    unfold UpperHalfPlane.denom
    fun_prop
  Continuous.inv₀ (h.comp UpperHalfPlane.continuous_toSL2R)
    fun _ => UpperHalfPlane.denom_ne_zero _ UpperHalfPlane.I

private lemma cg : Continuous g := by
  refine Continuous.comp (f := UpperHalfPlane.toSL2R)
    (g := scene Unit) ?_ UpperHalfPlane.continuous_toSL2R
  apply continuous_matrix
  intro i j
  simp only [scene_apply,motion_apply,reverseSign_apply]
  split_ifs <;> fun_prop

open Matrix in
private lemma tag [QueryActionLaws] (τ : ℍ) (x) :
    pairQ τ x = c τ * frame plusQ (g τ) x := by
  have em : scene Unit τ.toSL2R * (g τ)⁻¹ = 1 :=
    mul_nonsing_inv _ (by simp)
  rw [frame_apply]
  simpa only [UpperHalfPlane.toSL2R_smul_I, mulVec_mulVec, em, one_mulVec, c,
    plusQ, UpperHalfPlane.coe_I, div_eq_mul_inv, mul_comm ((UpperHalfPlane.denom _ _)⁻¹)] using
    QueryActionLaws.moves τ.toSL2R UpperHalfPlane.I ((g τ)⁻¹ *ᵥ x)

private lemma optimal [Digit] {C D k ε d : ℝ}
    (hc : 0 ≤ C) (hD : 0 ≤ D) (hr : 0 < Real.log k)
    (e : error .unit D C k ≤ ε * Real.log k)
    (h0 : 0 ≤ d)
    (lo : Real.log k - slack .unit D C k ≤ d^2)
    (hi : d ≤ √(Real.log k) + C) :
    |d^2 / Real.log k - 1| ≤ ε := by
  rw [div_sub_one hr.ne', abs_div, abs_of_pos hr, div_le_iff₀ hr]
  simp only [error,Therm.width_unit] at e
  have h : (1:ℝ) ≤ Digit.val := by exact_mod_cast Digit.prime.one_lt.le
  have s : 0 ≤ slack .unit D C k := by
    unfold slack
    rw [Therm.width_unit]
    have := Real.log_nonneg h
    positivity
  have t := pow_le_pow_left₀ h0 hi 2
  rw [add_sq,Real.sq_sqrt hr.le] at t
  have m := mul_nonneg (Real.sqrt_nonneg (Real.log k)) hc
  apply abs_le.mpr
  constructor <;> linarith [sq_nonneg C]

public lemma ActivationEstimate.transport [Digit] [Arena.Facts]
    {A : Arena} [A.Fold] {m : Meter A} {k toll} (law : m.Laws k toll)
    {P : ℕ} {l : Level} {n : ℕ} [Alphabet l.S] {e : box Duo n ≃ l.S}
    (he : DigitCoordinates P l (.radius n) e) {τ β R b}
    (w : Voyage τ β k R (l.starts b τ)) {C F}
    (lo : Lower 0 (receipt A w))
    (dst : dist (receipt A w) (A.read (l.coarse P) 1) ≤ √(Real.log k) + C)
    (q : ∀ d, m.Quiet 1 (receipt A w) (l.query P τ) d (F d)) :
    ActivationEstimate m k C F τ (star A e w) := by
  refine ⟨Lower.run lo e.symm, ?_, ?_⟩
  · rw [star, ← dist_run e,
      show run e (run e.symm (receipt A w)) = receipt A w from run_inv e.symm (receipt A w)]
    exact (he.step A).symm ▸ dst
  intro d Q _ u sym bd
  rw [star, law.fee_run]
  have f : (fun x q => tone (ask (pairQ τ)) u (e.symm x) q) =
      tone (l.query P τ) u := by
    funext x q
    apply congrArg (· * u q)
    exact (he.query τ (e.symm x)).symm.trans (congrArg _ (e.apply_symm_apply x))
  rw [f]
  exact q d Q u sym bd

section
variable [Digit] [Arena.Facts] [DigitBand.CropLaw] {α : Type} {A : α → Arena}
  [∀ i, (A i).FlagInterpolation] [∀ i, (A i).Fold]
  {f : Filter α} {k : α → ℝ} {m : ∀ i, Meter (A i)}
  [StateSpace.CoreFacts] [AmbientSpace.AmbientFacts] [QueryActionLaws]

private theorem runPoster (radiance : Glow) (pm : Postmark)
    (h : AsymptoticMeasurements f k m) {v} (s : ControlledSeed f k m .unit plusQ v) :
    AsymptoticActivation f k m (fun i => complexMaxwell .unit (v i)) := by
  obtain ⟨toll,law⟩ := h.laws
  constructor
  · intro K hK C F d ε he
    have wide := (radiance.applies h _ |>.complex s).1.2 (g '' K)
      (hK.image cg) (by rintro _ ⟨τ,-,rfl⟩; simp [g])
    let dd := max 16 d
    have d16 := le_max_left 16 d
    obtain ⟨L, Lc⟩ := hK.exists_bound_of_continuousOn cc.continuousOn
    obtain ⟨U,dist_bd⟩ := wide.dist_bound
    obtain ⟨V,q_bd⟩ := wide.quiet (L * dd)
    obtain ⟨M,M0,MU,MV,MC,MF⟩ :
        ∃ M : ℝ, 0 ≤ M ∧ U ≤ M ∧ V ≤ M ∧ C ≤ M ∧ F dd ≤ M :=
      ⟨max 0 (max (max U V) (max C (F dd))), by simp⟩
    obtain ⟨D₀,hD₀⟩ :=
      hK.exists_bound_of_continuousOn UpperHalfPlane.continuous_coe.continuousOn
    let D := max 0 D₀
    have hD : 0 ≤ D := le_max_left ..
    have dp : 0 ≤ 1 + D := by linarith
    filter_upwards [dist_bd,q_bd,
      h.grows.eventually (eventually_gt_atTop 1),
      h.grows.eventually ((error_limit .unit (1+D) M).eventually (ge_mem_nhds he)),
      (faint_const h.grows M).eventually (ge_mem_nhds he)] with i hi qi hk e fe
    filter_upwards [qi,eventually_ge_atTop (seat (k i))] with n qn nd τ hτ
    have hr := Real.log_pos hk
    have E := (div_le_iff₀ hr).mp e
    let step := (radial n : DigitBand Duo).step (A i) .unit 0
    have direct := (pair_blocks (Straddles.radial' nd)
      ((hD₀ τ hτ).trans (le_max_right 0 _))).direct hD
    have wd := seat_ok hk.le
    let goal := Therm.unit.width * √(Real.log (k i)) + M
    have aux (x : A i (box Duo n)) (lo : Lower 0 x) (dx : dist x step ≤ goal)
        (q : (m i).Quiet 1 x (ask (pairQ τ)) dd M) :
        ActivationError (m i) (k i) d ε τ x := by
      refine ⟨optimal M0 dp hr E dist_nonneg ?_ ?_,
        q.mono (le_max_right ..) ((div_le_iff₀ (Real.sqrt_pos.mpr hr)).mp fe), lo⟩
      · simpa using (law i).sharp .unit wd dp direct lo (q.mono d16 le_rfl)
      · simpa [goal] using dx
    have ht : g τ ∈ g '' K := ⟨_,hτ,rfl⟩
    let y := plume (complexMaxwell .unit (v i)) τ n
    have low : Lower 0 y := (caps_restrict ..).lower
    have dy : dist y step ≤ goal :=
      (dist_step ..).trans ((hi _ ht).trans (by simpa [goal]))
    have q : (m i).Quiet 1 y (ask (pairQ τ)) dd M := by
      have s := (qn _ ht).scale (c τ)
        (mul_le_mul_of_nonneg_right (Lc τ hτ) (show 0 ≤ dd by unfold dd; positivity))
      simp only [ask, ← tag] at s
      exact s.mono le_rfl MV
    refine ⟨aux y low dy q, fun x fx => ?_⟩
    have dx : dist x step ≤ goal := fx.close.trans (by simpa [goal])
    have qx := (fx.quiet dd).mono le_rfl MF
    exact ⟨aux x fx.lower dx qx, ((law i).near .unit wd dp direct
      fx.lower (qx.mono d16 le_rfl) dx low (q.mono d16 le_rfl) dy).trans E⟩
  · intro K hK B hB L hL
    obtain ⟨C,G,p⟩ := pm.rates K hK B hB L hL
    refine ⟨C,G toll, ?_⟩
    intro P l _ n hr k' hp
    filter_upwards [p l k' P (by rw [hr.high]; exact dvd_mul_right ..) hp] with R pay
    rintro i rfl τ ht β hb b e he w
    obtain ⟨dst,q⟩ := pay τ ht β hb b w (A i)
    exact .transport (law i) he w (pm.lower w (A i)).2 dst (q _ _ (law i))

omit [StateSpace.CoreFacts] [AmbientSpace.AmbientFacts] [QueryActionLaws] in
private theorem recognition (h : AsymptoticMeasurements f k m) {a} (p : AsymptoticActivation f k m a) :
    Recognition f k m a := by
  intro β g j n comes K hK τ ht w z y
  obtain ⟨toll,law⟩ := h.laws
  have tw : Tendsto w g atTop := h.grows.comp (outer.comp comes)
  have event (d ε : ℝ) (he : 0 < ε) :
      ∀ᶠ i in g, ActivationError (m (j i)) (w i) d ε (τ i) (y i) := by
    have b : ∀ᶠ s in full f, ∀ τ ∈ K, ActivationError (m s.1) (k s.1) d ε τ (plume (a s.1) τ s.2) := by
      rw [eventually_curry_iff]
      exact (p.showtime K hK 0 0 d ε he).mono fun _ hi =>
        hi.mono fun _ hn τ hτ => (hn τ hτ).1
    filter_upwards [comes.eventually b, ht] with i hx hi using hx _ hi
  have lo : ∀ᶠ i in g, Lower 0 (y i) := (event 0 1 zero_lt_one).mono fun _ hx => hx.lower
  have pass : Pass g w id (fun i => m (j i)) 1 y z := by
    rintro Q _ u sym ⟨d,bd⟩
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [event d _ (half_pos hε), tw.eventually (eventually_gt_atTop 1)] with i hi hw
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (div_nonneg ((law _).nonneg ..) (Real.sqrt_nonneg _))]
    exact lt_of_le_of_lt
      ((div_le_iff₀ (Real.sqrt_pos.mpr (Real.log_pos hw))).mpr (hi.tests _ _ (sym i) (bd i)))
      (half_lt_self hε)
  have pay : Tendsto (fun i => payment (w i) (y i)) g (𝓝 1) :=
    Metric.tendsto_nhds.mpr fun _ he =>
      (event 0 _ (half_pos he)).mono fun i hi =>
        Real.dist_eq _ _ ▸ lt_of_le_of_lt hi.optimal (half_lt_self he)
  refine ⟨pass, pay, fun x low px => ?_⟩
  obtain ⟨D,hD⟩ := hK.exists_bound_of_continuousOn UpperHalfPlane.continuous_coe.continuousOn
  have blocks : ∀ᶠ i in g, Blocks leadPair (seat (w i)) (max 0 D) (fun _ => z i) := by
    have b : ∀ᶠ p in full f, seat (k p.1) ≤ p.2 :=
      eventually_curry_iff.mpr (.of_forall fun i => eventually_ge_atTop (seat (k i)))
    filter_upwards [comes.eventually b, ht] with i room hi
    exact pair_blocks (Straddles.radial' room) ((hD _ hi).trans (le_max_right ..))
  have game : Cost g w (fun i => m (j i)) :=
    cost (.of_forall fun i => ⟨_,law _⟩)
  obtain ⟨price,win,-⟩ :=
    game tw .unit (fun i => radial (n i)) (fun _ => leadPair) _ _
      (fun i _ => z i) (le_max_left ..) (seat_like tw) blocks x ⟨low,fun _ => px⟩
  rw [show (Nat.card Unit : ℝ) * Therm.unit.width ^ 2 = 1 by simp] at price win
  exact ⟨price, fun h => win y ⟨lo, fun _ => pass.weaken⟩ h pay⟩

end

public theorem ActivationFrameLaws.of_prerequisites
    [Arena.Facts] [DigitBand.CropLaw] [StateSpace.CoreFacts] [AmbientSpace.AmbientFacts]
    [QueryActionLaws] (radiance : Glow) (pm : Postmark) :
    ActivationFrameLaws where
  frame := ⟨_,cc,cg,fun _ => ⟨cn _, tag _⟩⟩
  absorb h := h.scale
  lights h s :=
    have p := runPoster radiance pm h s
    ⟨p, recognition h p⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Noon
