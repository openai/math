module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetWidths.SignedEnergy
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.PureTargets
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus.DirichletIntegral
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryCosts.SurfaceFilling
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.CollarJets
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.DiskNaturality


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetWidths

open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel Presentation ShiftedLattice CAT Circuit Filter JetCost
open scoped Topology Kronecker

open Disk MeasureTheory

universe u

/-- Arbitrarily fine meshes with Taylor controls. To be discharged using
monomial Taylor estimates. -/
def ArbitrarilyFine : Prop :=
  ∀ M > 0, ∀ ε > 0, ∀ A : ℝ, ∃ k : ℕ+, A ≤ (k.val : ℝ) ∧ Fine k M ε

lemma ArbitrarilyFine.mesh (stock : ArbitrarilyFine)
    {ι : Type} (w : ThermalScale ι) {M c ε d : ℝ}
    (hM : 0 < M) (hc : 0 < c) (he : 0 < ε) (hd : 0 < d) :
    ∃ (k : ℕ+) (p : ι → ℕ+),
      Fine k M ε ∧ pitch k M ≤ d ∧ Mesh w (long k p) p M (pitch k M) c := by
  obtain ⟨k,hk,hf⟩ := stock M hM ε he (max (M / d) (max 2 (1 / c)))
  rw [max_le_iff, max_le_iff, div_le_iff₀' hd, div_le_iff₀' hc] at hk
  have sp := span_slice w (pitch_pos k hM)
  refine ⟨k, _, hf, (div_le_iff₀ (by positivity)).mpr hk.1,
    sp.long, sp, fun i => ?_, fun i => ?_⟩
  · have h : 2 ≤ k.val := by exact_mod_cast hk.2.1
    rw [long, PNat.mul_coe]
    exact h.trans (Nat.le_mul_of_pos_right _ (by positivity))
  · rw [long, PNat.mul_coe, Nat.cast_mul, ← mul_assoc]
    exact le_mul_of_one_le_left (by positivity) hk.2.2
section

variable {ι J S : Type} {W : Env ι} {X : ThermalReg W.thermalScale}
  [Sound] [HasCellAction] [Stabilize.{1,1}] [HasInterchange] [Window.Supports]
  {Y : Type u} [MetricSpace Y] [WSpace Y]
  {loc : Y → Cell W X} {R : ℝ}

variable [TopologicalSpace S] [ChartedSpace ℂ S] {P : J → Port S} {a : J → Y} {f : S → Y}

/-- Transport the collar bounds to raw cells. -/
private lemma collar (v : Venue loc R) (hr : 0 ≤ R) {D C : ℝ}
    (calm : Calm.{1} P D C) (hf : Filled P a f)
    {t : ℝ} (ht : t ∈ Set.Icc 0 D) (i : J) (z : Circle) :
    Strip (loc (a i)) (loc (f ((P i).read t z))) (C * (R+R) * t) ∧
    ∀ w, dist (loc (f ((P i).read t z))) (loc (f ((P i).read t w))) ≤
      C * (R+R) * t * dist z w := by
  have g := hf.map v.wMap
  have base (j k) := (v.strip (a j)).trans (v.strip (a k)).symm
  constructor
  · have h := calm.tested tester_call g (add_nonneg hr hr)
      (fun j k => by
        simpa only [Function.comp_apply, Stable.call_pure] using
          (strip_iff.mp (base j k)).2.le) i ht z
    simp only [Function.comp_apply, Stable.call_pure] at h
    exact strip_iff.mpr ⟨h.2.1.antisymm (call_nonneg ..), h.1.antisymm (call_nonneg ..)⟩
  · simpa only [Function.comp_apply, Stable.dist_pure] using
      (calm.ordinary g (D := R+R) (fun j k => by
        simpa only [Function.comp_apply, Stable.dist_pure] using (base j k).dist_le) i ht z).2.1

variable [IsSurface S] [CompactSpace S] [Fintype J]
variable [Water.{0}] [WeakCalculus.Green]

private lemma balanced (v : Venue loc R) (hp : Legal P) (hf : Filled P a f)
    {t : ℝ} (ht : 0 < t) (h : Legal (puff P t)) :
    ∑ i, (∫ z, vol (loc (f ((P i).read t z))) - vol (loc (a i)) ∂OAI.Analysis.Harmonic.circleMeasure) = 0 := by
  have f' := (hf.map v.wMap).map vol_map
  simpa only [tsum_fintype, Function.comp_apply, Stable.vol_pure] using
    WeakCalculus.Green.balance hp
      ⟨(Water.supply hp ℝ).lip f', f'.eq, fun c => by
        simpa only [(c.isOpen_inter_preimage hp.isOpen_ocean).interior_eq]
          using (real_wHolo_iff.mp (f'.weakHarmonic c)).2⟩ ht h

variable [DecidableEq J] [Nonempty J]
  [Space Y] [DiskSpace Y]
  {s : MeromorphicJets.Seed S J}
  {t τ M : ℝ}

private def overhead (J : Type) [Fintype J] (M : ℝ) : ℝ :=
  Real.pi * Fintype.card J * (dues M + 4 * M * (M + 5))

/-- One step. Mesh and shift overheads are quadratic in relative step. -/
private lemma passage (v : Venue loc R) (hr : 0 ≤ R) (hf : Filled P a f)
    {D C : ℝ} (calm : Calm.{1} P D C)
    (ht : 0 < t) (ht₁ : t ≤ 1) (htD : t ≤ D) (puff : Legal (puff P t))
    (hM : 0 < M) (width : R + R ≤ M) (wide : C * (R+R) ≤ M)
    (hτ : 0 < τ) (hs : τ ≤ 1/2) (hd : drift t ≤ τ^2)
    {e : J → ℝ} (he : ∀ i, |e i| ≤ 1)
    {k : ℕ+} {p : ι → ℕ+} {C' w : ℝ} {scope : MeromorphicJets.Scope S}
    (σ : Station s P scope W.thermalScale (long k p) p M (pitch k M) C' w R (τ^2 * t))
    (htw : t ≤ w) (fine : Fine k M (τ^2 * t)) (b : J → Y) :
    let h := τ * t
    let c := slide a b h
    tally s (widen P (h • e)) (long k p) M (loc ∘ c) - tally s P (long k p) M (loc ∘ a) ≤
      depthBill P f a c e t h + overhead J M * (h ^ 2 / t) := by
  intro h c
  let u := h • e
  have pos : 0 < h := mul_pos hτ ht
  have small : h ≤ t := mul_le_of_le_one_left ht.le (by linarith)
  have hu (i) : |u i| ≤ h := by
    unfold u
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos pos]
    exact mul_le_of_le_one_right pos.le (he i)

  -- bounded strip speed
  have move (i) : Strip (loc (a i)) (loc (c i)) (M * h) := by
    have k := (Strip.refl (loc (a i)) le_rfl).chord
      (((v.strip (a i)).trans (v.strip (b i)).symm).mono width) (step h)
    rw [chord_same, mul_zero, zero_add, ← v.isometry.map_chord,
      show (step h : ℝ) = h from congrArg Subtype.val
        (Set.projIcc_of_mem _ ⟨pos.le,small.trans ht₁⟩), mul_comm h M] at k
    exact k

  have rad := collar v hr calm hf ⟨ht.le,htD⟩
  have size : C * (R + R) * t ≤ M * t := by gcongr
  have trip : Trip P (loc ∘ f) (loc ∘ a) (loc ∘ c) u t M w R (M * t) (2 * M * h) := by
    refine ⟨ht, ht₁, htw, puff, fun i => (hu i).trans small, glow_filled v hf,
      fun i _ hx => congrArg loc (hf.eq i hx), fun i => v.strip _, fun x => v.strip _,
      fun i z w => ((rad i z).2 w).trans
        (mul_le_mul_of_nonneg_right size dist_nonneg), fun i x hx => ?_⟩
    refine (shift_mono_right _ ?_).trans (move i).lower
    have hh : |u i * x| ≤ h * M :=
      (abs_mul ..).le.trans (mul_le_mul (hu i) hx (abs_nonneg _) pos.le)
    linarith only [(abs_le.mp hh).1]

  let y i z := loc (f ((P i).read t z))
  have cont (i) : Continuous (y i) :=
    (LipschitzWith.of_dist_le_mul (K := ⟨M * t, by positivity⟩) (trip.lip i)).continuous
  have packed := manifest_le (a := loc ∘ a) (c := loc ∘ c)
    hτ hs ht hM hu (fun i => (move i).dist_le) cont
    (fun i z => (rad i z).1.mono (size.trans_eq (mul_comm ..)))
    (balanced v σ.hp hf ht puff)
    (fine.small.trans (mul_le_of_le_one_right (by positivity) ht₁))
  simp only [y, u, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
    v.isometry.dist_eq] at packed
  refine (trip.tally_le σ fine).trans ?_
  rw [depthBill, overhead, show h ^ 2 / t = τ^2 * t by dsimp [h]; field_simp]
  simp only [Function.comp_apply, u, h] at packed ⊢
  linear_combination Real.pi * packed +
    (4 * Real.pi * Fintype.card J * M * (M * t)) * hd

end

lemma outflow [MeromorphicJets.Streams] [Water.{0}] [WeakCalculus.Green] [Water.{1}]
    (stock : ArbitrarilyFine) : EnergyVariationBound.{u} := by
  intro _ _ _ _ _ S _ _ _ _ J _ _ _ s P hp hs ι W X Y _ _ _ _ _ _ loc R v a b e he f hf
  have hr := (v.strip (Classical.arbitrary Y)).nonneg
  have cur := MeromorphicJets.Streams.current hp hs
  obtain ⟨scope, ready⟩ := cur.exists_scope
  obtain ⟨C', _, w, hw, c, hc, U, hU, mesh⟩ := stations hp cur ready R
  obtain ⟨r, rpos, dec⟩ := decay_down cur
  have base : Decay s P r := by simpa using dec 0 (fun _ => rpos.le)
  obtain ⟨D,C,hD,_,h⟩ := Water.calm.{1} hp
  specialize h 0 (fun _ => by simpa using hD.le)
  rw [widen_zero] at h
  obtain ⟨puff,calm⟩ := h
  obtain ⟨M,hU',width,wide,deep⟩ : ∃ M : ℝ, U ≤ M ∧ R + R ≤ M ∧
      C * (R+R) ≤ M ∧ 2 * R / r ≤ M :=
    ((eventually_ge_atTop U).and
      ((eventually_ge_atTop _).and ((eventually_ge_atTop _).and (eventually_ge_atTop _)))).exists
  rw [div_le_iff₀' rpos] at deep
  have hM := hU.trans_le hU'
  refine ⟨overhead J M, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1/2 by norm_num)] with τ ⟨hτ, hs'⟩
  have small (q : ℝ) (hq : 0 < q) : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ≤ q :=
    (eventually_le_nhds hq).filter_mono nhdsWithin_le_nhds
  filter_upwards [Ioc_mem_nhdsGT hD, small 1 zero_lt_one, small w hw, small r rpos,
    drift_small.eventually (eventually_le_nhds (pow_pos hτ 2))]
    with t ⟨ht,htD⟩ ht₁ htw htr hd
  intro h a'
  have pos : 0 < τ ^ 2 * t := by positivity
  obtain ⟨d,dpos,get⟩ := mesh M hU' _ pos
  obtain ⟨k,p,fine,pitch,mesh'⟩ := stock.mesh W.thermalScale hM hc pos dpos
  obtain ⟨σ⟩ := get _ pitch mesh'
  have locs (a : J → Y) (i) : Strip ((loc ∘ a) i) (cellO W X) R := v.strip _
  have dec' := dec (h • e) (fun i => by
    rw [Pi.smul_apply, smul_eq_mul]
    have step : h ≤ t := mul_le_of_le_one_left ht.le (by linarith)
    exact ((mul_le_of_le_one_right (mul_pos hτ ht).le
      ((le_abs_self _).trans (he i))).trans step).trans htr)
  rw [base.pool_eq mesh'.depth (locs a) deep, dec'.pool_eq mesh'.depth (locs a') deep]
  exact passage v hr hf calm ht ht₁ htD (puff.puff_mono htD)
    hM width wide hτ hs' hd he σ htw fine b


lemma fineStock : ArbitrarilyFine := by
  intro M hM ε he A
  let σ := ε / M / 4
  have hσ : 0 < σ := by unfold σ; positivity
  obtain ⟨D,hD,good⟩ := taylorCoefficient_zpow hσ
  obtain ⟨l,hl⟩ := exists_nat_ge (max A (max (M / ε) (D / (2 * σ))))
  rw [max_le_iff, max_le_iff] at hl
  have lp := lt_of_lt_of_le (by positivity) hl.2.1
  let k : ℕ+ := ⟨l, by exact_mod_cast lp⟩
  refine ⟨k, hl.1, (div_le_iff₀ lp).mpr ((div_le_iff₀' he).mp hl.2.1), ?_⟩
  intro n i hi m hm t ht z hz hz'
  refine (good t ht m i z hz hz').trans (Real.exp_le_exp.mpr ?_)
  have m' : |(m:ℝ)| ≤ 2 * (k * n : ℕ+).val := by exact_mod_cast hm
  have one := mul_le_mul_of_nonneg_left m' hσ.le
  have d : D ≤ 2 * σ * k.val := (div_le_iff₀' (by positivity)).mp hl.2.2
  have two := mul_le_mul d (show (i:ℝ) ≤ n.val by exact_mod_cast hi.le)
    (by positivity) (by positivity)
  rw [PNat.mul_coe, Nat.cast_mul] at one ⊢
  unfold σ at *
  linarith only [one,two]

theorem Sail.of_prerequisites :
    HasInterchange → MeromorphicJets.Streams → Water.{0} → Water.{1} → WeakCalculus.Green → PureSpaceCriterion.{u} → Sail.{u} :=
  fun _ _ _ _ _ _ => runoff views (outflow fineStock)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetWidths

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost

theorem Bloom.of_prerequisites : JetWidths.Sail.{1} → Bloom :=
  fun _ => ⟨fun _ h => JetWidths.Sail.pure h⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost
