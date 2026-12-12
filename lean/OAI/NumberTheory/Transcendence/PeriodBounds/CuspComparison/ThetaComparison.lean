module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.CuspCost
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.CuspPaths
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.CuspRegularization
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.MatrixTransfer


noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.LocalCusp

open OAI.NumberTheory.Transcendence.Schanuel Circuit CAT
open ThetaGates GateCosts SurfaceMetric SurfaceEnergy
open Filter Set
open scoped MatrixGroups UpperHalfPlane Topology NNReal Matrix.Norms.Elementwise

variable {l : ThetaGates.Level}

public lemma twineHalf [Gates] (b : ThetaGates.Frame) (w w' : l.Half) :
    ∃ u : ComplexGL l.Wire, ComplexGL.Uni u ∧ ∀ τ : ℍ,
      unitsOrOne (l.gate b w' τ) = unitsOrOne (l.gate b w τ) * (fun _ => u) := by
  choose v unitary _ _ eqn using Gates.change_half l w w'
  have h : IsUnit v :=
    Pi.isUnit_iff.mpr fun p => isUnit_iff_exists_inv'.mpr ⟨_, (unitary p).1⟩
  refine ⟨ComplexGL.block (unitsOrOne v), .block (fun p => shroud_uni (unitary p)), fun τ => ?_⟩
  funext f
  apply Units.ext
  rw [Pi.mul_apply, Units.val_mul, shroudAll_ctrl h,
    shroudAll_val (Gates.unit ..), shroudAll_val (Gates.unit ..)]
  have e : l.block w' τ (l.coord b f) = l.block w τ (l.coord b f) * v := funext fun _ => eqn ..
  rw [Level.gate, Level.gate, e, mul_assoc]
  exact congrArg (l.wave * ·) (map_mul ((Matrix.reindexRingEquiv ℂ (Equiv.prodComm Bool l.A)).toRingHom.comp
    (Matrix.blockDiagonalRingHom ..)) (l.block w τ (l.coord b f)) v)

variable [InterpolationSystem] [Digit] (F : ThermalInput) [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)] (n : ℕ)

private lemma swing [Gates] (b b' : ThetaGates.Frame) (w : l.Half) (γ : SL(2,ℤ))
    (h : refract γ b = b') (τ : ℍ) (t D) :
    travel (unitsOrOne (l.gate b' w (γ • τ))) (bar l F n t D) =
      run (F.mapG n (l.faceChange b b' γ)) (travel (unitsOrOne (l.gate b w τ)) (bar l F n t D)) := by
  obtain ⟨s⟩ := Gates.turn l b b' w γ h
  apply travel_change _ _ _ _ _ (Gates.unit ..) (Gates.unit ..) s.e _ s.unitaryU
  rw [← s.separation]
  exact s.total_eq τ

private lemma flat [Gates] : CuspInputEstimates l F n where
  input b b' w γ h := by
    let g := unitsOrOne (l.gate b w UpperHalfPlane.I)
    let g' := unitsOrOne (l.gate b' w (γ • UpperHalfPlane.I))
    refine ⟨(ComplexGL.block g')⁻¹ * ComplexGL.perm (l.faceChange b b' γ) * ComplexGL.block g, ?_, ?_⟩
    · rw [Units.val_mul, Units.val_mul, Matrix.coe_units_inv,
        shroudAll_ctrl (Gates.unit ..), shroudAll_ctrl (Gates.unit ..)]
      rfl
    · intro t D
      rw [mul_assoc, ride_mul, ride_mul, run_seq, run_seq, ride_perm]
      change run _ (run _ (travel g _)) = _
      rw [← swing _ _ _ _ _ _ h, travel, ← run_seq, ← ride_mul, inv_mul_cancel, ride_one, run_id]
  output b b' γ h D := by
    obtain ⟨s⟩ := Gates.turn l b b' l.half γ h
    have step : ComplexGL.perm (l.faceChange b b' γ) =
        ComplexGL.perm (s.e.prodCongr (Equiv.refl _)) *
          ComplexGL.block (fun f => ComplexGL.perm (s.d f)) := by
      ext ⟨f,i⟩ ⟨g,j⟩
      rw [ComplexGL.perm_mul_apply, ComplexGL.block_apply, ComplexGL.perm_apply, ComplexGL.perm_apply, s.pixel]
      simp [Equiv.symm_apply_eq, ite_and]
      split
      · subst f; simp
      · rfl
    refine ⟨?_, _, rfl, ride_perm ..⟩
    rw [← ride_perm, step, ride_mul, run_seq, ride_perm]
    change run _ (travel _ _) = _
    rw [fixed _ _ _ _ (fun _ => .perm _)]
    exact map_reader ..
  all_unitaries _ h D := fixed _ _ _ _ h
  routed b b' w w' γ h τ g g' h0 h1 t D := by
    have e : g = unitsOrOne (l.gate b w τ) := by
      funext f; apply Units.ext
      rw [h0, shroudAll_val (Gates.unit ..)]
    have e' : g' = unitsOrOne (l.gate b' w' (γ • τ)) := by
      funext f; apply Units.ext
      rw [h1, shroudAll_val (Gates.unit ..)]
    obtain ⟨u, hu, obs⟩ := twineHalf b' w w'
    rw [e, e', ← swing _ _ _ _ _ _ h, obs, travel_mul, bar, travel_reader _ _ _ _ _ hu]

local notation "T" => Dome F.C F.Bin (F.page n l.GridCoordinate)

omit [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)] in
/-- Orbit cushions allow forward *and inverse* variation without differentiating inverses. -/
public lemma control {A : Set T} {t : ℝ≥0} (m : Modest A t)
    {g : ℂ → l.Cloud} {S : Set ℂ} (s : IsOpen S) (hg : DifferentiableOn ℂ g S)
    (hu : ∀ z ∈ S, IsUnit (g z)) {z} (hz : z ∈ S) :
    let e := rotor F n ∘ unitsOrOne ∘ g
    ∃ U ∈ 𝓝 z, ∃ L : ℝ≥0, ∀ a ∈ A,
      HolderOnWith L t (fun w => e w a) U ∧ HolderOnWith L t (fun w => (e w).symm a) U := by
  intro e
  obtain ⟨K, kc, kz, ks⟩ := exists_compact_subset s hz
  have gl := kc.image_of_continuousOn (hg.continuousOn.mono ks)
  have units : ∀ a ∈ g '' K, IsUnit a := by rintro _ ⟨x,h,rfl⟩; exact hu _ (ks h)
  let pad := insert 1 ((fun a => (unitsOrOne a)⁻¹) '' (g '' K))
  have padc : IsCompact pad :=
    (gl.image_of_continuousOn (shroudAll_cont.mono (fun x h => units x h)).inv).insert 1
  obtain ⟨C, c, est⟩ := (m.orbit padc).compact_shroud gl units
  obtain ⟨B, V, vz, lip⟩ := (hg.analyticOnNhd s z hz).hasStrictFDerivAt.exists_lipschitzOnWith
  let C' : ℝ≥0 := ⟨C,c⟩
  let L := C' * B ^ (t : ℝ)
  have key (a : T) (ha : a ∈ orbit A pad) :
      HolderOnWith L t (fun w => e w a) (K ∩ V) := by
    have h : HolderOnWith C' t (fun v => travel (unitsOrOne v) a) (g '' K) := by
      intro x hx y hy
      rw [edist_nndist, edist_nndist, ← ENNReal.coe_rpow_of_nonneg _ t.coe_nonneg,
        ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_rpow]
      exact est _ hx _ hy _ ha
    have u := h.comp ((lip.mono (inter_subset_right (s := K))).holderOnWith)
      (fun x hx => mem_image_of_mem _ hx.1)
    rw [mul_one] at u
    exact u
  refine ⟨_, inter_mem (mem_interior_iff_mem_nhds.mp kz) vz, L, fun a ha =>
    ⟨key _ ⟨_, ha, 1, mem_insert _ _, (travel_one _).symm⟩, ?_⟩⟩
  intro x hx y hy
  have hx' : (e x).symm a ∈ orbit A pad :=
    ⟨_, ha, _, Or.inr (mem_image_of_mem _ (mem_image_of_mem _ hx.1)), rfl⟩
  have d := key _ hx' _ hx _ hy
  dsimp only at d ⊢
  rw [IsometryEquiv.apply_symm_apply] at d
  rw [← (e y).edist_eq, IsometryEquiv.apply_symm_apply, edist_comm]
  exact d

open Metric Function.Periodic

public lemma job [F.MatchedTemperature] [Triad] [Gates] [CuspPhaseLaws]
    {H M : ℝ} (hi : 1 ≤ H) (hc : 0 ≤ M) (bd : Bearing H M)
    {R : SurfaceMetric.LevelThreeModel} {r : Roof R.p} (s : LevelThreeCuspData R r)
    (m : Comb l) {b : ThetaGates.Frame} {w : l.Half} (dark : CuspControl r b w) :
    ∃ j : CuspCorrectionData s (rotor F n ∘ unitsOrOne ∘ l.gate b w) (bar l F n 0) H
      (200 * (F.unit n / F.k)) (M * (F.unit n / F.k)) (F.unit n ^ 2 / F.k * 4001),
      j.Q = bar l F n 1 ∧ j.O = bar l F n 1 ∧ j.L = slack l F ∧
      ∀ i, ∃ (v : l.Rates) (p : ℂ → l.Cloud),
        (∀ D, j.ray i D = mast F n D v (unitOrOne v.U)) ∧
        (∀ D z, j.tail i D z = travel (unitsOrOne (p z)) (bar l F n 1 D)) ∧
        v.Charted b w (s.β i) ∧ DifferentiableOn ℂ p (ball 0 1) ∧
        (∀ z ∈ ball (0 : ℂ) 1, IsUnit (p z)) ∧
        ∀ τ : ℍ, p (qParam (s.w i) τ) =
          l.gate b w (s.β i • τ) * fun f => v.U *
            Matrix.diagonal (fun k => Complex.exp ((-(τ : ℂ) * Complex.I - H) * v.r f k)) := by
  let g := unitsOrOne ∘ l.gate b w
  have gi (τ τ') (h : r.q τ = r.q τ') : g τ = g τ' := by
    obtain ⟨γ, hγ, rfl⟩ := (Triad.kernel_iff R r τ τ').mp h
    exact congrArg unitsOrOne (Gates.const_dark l b w γ (dark γ hγ) τ).symm
  have raw (τ f) : (g τ f).val = l.gate b w τ f := shroudAll_val (Gates.unit ..) f
  let U := {z : ℂ | 0 < z.im}
  have u : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  let f := l.gate b w ∘ UpperHalfPlane.ofComplex
  have unit : ∀ z ∈ U, IsUnit (f z) := fun _ _ => Gates.unit ..
  have hol : DifferentiableOn ℂ f U :=
    fun z hz => (Gates.holo l b w ⟨z,hz⟩).differentiableWithinAt
  have gc : Continuous g := by
    have c := ((shroudAll_cont.comp hol.continuousOn unit).comp_continuous
      UpperHalfPlane.continuous_coe (fun τ => τ.coe_im_pos))
    simpa [g, f, Function.comp_def] using c
  choose v p chart dp pu decode using fun i => dark_tail dark s i H
  let V (i) := unitOrOne (v i).U
  have vu (i) : ComplexGL.Uni (V i) := shroud_uni (v i).unitaryU
  have vv (i) : (V i).val = (v i).U :=
    shroud_val (isUnit_iff_exists_inv'.mpr ⟨_, (v i).unitaryU.1⟩)
  have beam (i D) := rod F n D m (v i) (V i) (vu i) (travel_reader F n _ _ _ (vu i))
  choose a nonneg slow isray using fun i D => (beam i D).2.2
  obtain ⟨K,keep,⟨t,hmod⟩,mem⟩ := enclosure F n s v V g gc gi H
  have ref : Modest {a : T | Tuned a} (1 : ℝ≥0) := by
    rw [NNReal.coe_one]; exact Tuned.modest ThermalInput.MatchedTemperature.charge
  have temp := F.k_pos
  have scale := F.unit_pos n
  refine ⟨{
    high := hi
    speed_const := by positivity
    error_const := by positivity
    extra_const := by positivity
    Q := bar l F n 1
    O := bar l F n 1
    L := slack l F
    length_pos := slack_pos F
    ray := fun i D => mast F n D (v i) (V i)
    a := a
    speed_pos := nonneg
    speed := slow
    zero := fun i D => (beam i D).1
    dist_ray := fun i D x _ y _ => isray i D x y
    extra := fun i D => (beam i D).2.1
    error := fun D τ h => bd F n D b w τ h (g τ) (raw τ)
    tail := fun i D z => travel (unitsOrOne (p i z)) (bar l F n 1 D)
    tail_eq := fun i D τ _ => reach F n D (v i) (V i) H τ (g _) _ ?_
    tail_w := fun i D => ref.wholo_shroud (.const _ _) (fun _ _ => tuned F n D) (pu i) (dp i)
    tail_lip := ?_
    gate_inv := fun τ τ' h => congrArg (rotor F n) (gi τ τ' h)
    gate_w := fun τ => PreservesInterpolation.wMap_run (ride F n (ComplexGL.block (g τ)))
    ref_lip := ?_
    back_lip := ?_
    K := fun _ => K
    closed := fun _ => keep.closed
    convex := fun _ => keep.convex
    stable := fun _ => keep.stable
    P_mem := fun D => (mem D).1
    Q_mem := fun D => (mem D).2.1
    ray_mem := fun i D => (mem D).2.2.1 i
    back_mem := fun D => (mem D).2.2.2
    regular := ?_
    action := fun _ _ _ hsub _ hw hm =>
      hmod.wholo_shroud hw hm (fun z h => unit z (hsub z h)) (hol.mono fun _ => hsub _)
  }, rfl, rfl, rfl,
     fun i => ⟨v i, p i, fun _ => rfl, fun _ _ => rfl, chart i, dp i, pu i, decode i⟩⟩
  · have mem : qParam (s.w i) τ ∈ ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.mpr (norm_qParam_lt_one (by exact_mod_cast s.pos i) τ.coe_im_pos)
    intro j
    rw [shroudAll_val (pu i _ mem), decode, vv, raw]
    rfl
  · intro i z hz
    obtain ⟨W, wh, B, ok⟩ := control F n ref isOpen_ball (dp i) (pu i) hz
    exact ⟨W, wh, B, fun D => holderOnWith_one.mp (ok _ (tuned F n D)).1⟩
  · intro z hz
    obtain ⟨W, wh, B, ok⟩ := control F n ref u hol unit (z := z) hz
    exact ⟨W, wh, B, fun D => holderOnWith_one.mp (ok _ (tuned F n D)).1⟩
  · intro z hz
    obtain ⟨W, wh, B, ok⟩ := control F n ref u hol unit (z := z) hz
    exact ⟨W, wh, B, fun D => holderOnWith_one.mp (ok _ (tuned F n D)).2⟩
  · intro z hz
    obtain ⟨W, wh, B, ok⟩ := control F n (t := ⟨t,hmod.pos.le⟩) hmod u hol unit (z := z) hz
    exact ⟨W, wh, B, _, hmod.pos, fun _ x hx => (ok x hx).1⟩

omit [InterpolationSystem] [Digit] in
public theorem Coupon.of_prerequisites [Triad] [Gates] [CuspPhaseLaws] [Weld.{1}] : Coupon where
  wet := CuspPhaseLaws.wet
  reef := Triad.reef
  gates b w τ := by
    have h := Gates.unit _ b w τ
    exact ⟨_, shroudAll_val h, shroudAll_ctrl h⟩
  flat := by intros _ _ F _ _ _ n _; exact LocalCusp.flat F n
  deep := by
    intro R l b w
    obtain ⟨A,h,_,dark⟩ := Gates.dark _ b w
    obtain ⟨r,K,d⟩ := Triad.deep R A _ (Gates.den_pos l)
    exact ⟨r, fun γ hg => dark γ (K hg), d⟩
  weld := by
    refine ⟨toll, by unfold toll; positivity, fun H => ?_⟩
    obtain ⟨M,h,bear⟩ := error (max H 2)
    have hi : 1 ≤ max H 2 := le_trans (by norm_num) (le_max_right H 2)
    refine ⟨levy M, by unfold levy; positivity, ?_⟩
    intro _ _ F _ _ _ n R r l m b w dark
    obtain ⟨s⟩ := Triad.spires R r
    obtain ⟨forge, _⟩ := job F n hi h bear s m dark
    exact finish F n (le_max_left ..) (LocalCusp.flat F n)
      (fun τ => shroudAll_val (Gates.unit l b w τ)) forge

end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.LocalCusp
