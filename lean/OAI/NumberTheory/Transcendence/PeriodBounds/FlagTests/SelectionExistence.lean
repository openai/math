module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.TemplateSelection
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.ProbeShifts
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.Realization
import Mathlib.MeasureTheory.Integral.Average

/-!
# Lease existence, including benchmark-varying licence

Adapts Conjecture.Template.Width (especially JointEstimates, Probes); see also
Pegs, VolumeComparison.JointSampling.Pick.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests

open ExactCosts Arith MeasureTheory Filter Topology ENNReal
open OAI.NumberTheory.Transcendence.Schanuel Presentation Trial
open SectorLimits (FiniteEdge)
open scoped EmbeddingLaw

variable {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    {S : Set RPlace} (D : Roof K S) {v : RPlace} {ι : Type}

public lemma test_radix (v : RPlace) :
    ∃ L : ℕ, L.Prime ∧ ∀ {f}, Here f v → f.Allows L := by
  cases v with
  | none =>
    refine ⟨2,Nat.prime_two,fun {f} hf => ?_⟩
    rw [hf.arch_iff.mpr rfl]
    exact Nat.prime_two.pos
  | some p =>
    obtain ⟨L,l,h⟩ := Nat.exists_infinite_primes (p.val+1)
    exact ⟨L,h,fun k => (k.allows L).mpr ((Nat.coprime_primes p.property h).mpr (ne_of_lt l))⟩

-- As in Ceiling.skirt, Ceiling.here.
public lemma VaryingPriceBound.skirt {D : ι → Roof K S} {C : PriceSystem ι} (h : VaryingPriceBound D v C) :
    ∀ᶠ i in C.U, Skirt (profiles D i) ⊥ (.id _) (C.wheel i) :=
  h.mono fun _ ⟨_,cool,e⟩ => e.skirt _ _ cool

private lemma VaryingPriceBound.here {D : ι → Roof K S} {C : PriceSystem ι} (h : VaryingPriceBound D v C) :
    Here C.fire v :=
  let ⟨_,_,_,e⟩ := h.exists
  Matches.here e

variable [FiniteEdge]

public lemma lease_pair (D : ι → Roof K S) {C : PriceSystem ι} (ha : C.fire.Armed) (h : VaryingPriceBound D v C) :
    ∃ n : ColdModel C.mood, PairingV C n (profiles D) := by
  obtain ⟨n,en,hn⟩ := exists_snowbank FiniteEdge.icicle C.mood D C.side
  exact ⟨n,hn,en,h.skirt,ha⟩

variable [ColdSwitchLaws] [Slate]
variable (hv : v ∈ S) (m : Mount v)
  (L : ℕ) [Fact L.Prime] (ha : ∀ {f}, Here f v → f.Allows L)

private abbrev Test := Side × Code

private abbrev check (c : Test) (s : ℝ) {t} :=
  fine L D.bench.z s c.1 c.2 m (t := t)

private def SafeSet (R : Roof K S → ∀ _s t : ℝ, Set (Warm v t)) :=
  ∀ {ι : Type} (D : ι → Roof K S) (b : ChargeScale ι) (c : Test) {δ : ℝ}, 0 < δ →
    ∀ᶠ i in b.U, ∀ Q ∈ R (D i) (b.step i) (b.t i), |check (D i) m L c (b.step i) Q| < δ

private abbrev law {t : ℝ} (ht : 0 < t) := (D.sheet _ ht).joint v hv

private abbrev mass (R : ∀ _s t : ℝ, Set (Warm v t)) (s) {t : ℝ} (ht : 0 < t) :=
  law D hv ht (Prod.snd ⁻¹' R s t)

private def FullMass (R : Roof K S → ∀ _s t : ℝ, Set (Warm v t)) :=
  ∀ {ι : Type} (D : ι → Roof K S) (b : ChargeScale ι),
    Tendsto (fun i => mass (D i) hv (R (D i)) (b.step i) (b.t_pos i)) b.U (𝓝 1)

private def purse {t step : ℝ} (ht : 0 < t) (hs : 0 < step) :
    Economy m D.bench.z t step where
  good := Cool D
  skirt h _ := Matches.skirt D _ (m.agrees _) h
  E f := ∫ z, f (Prod.snd z) ∂(law D hv ht)
  spends f := Integrable (fun z => f (Prod.snd z)) (law D hv ht)
  upper h := by
    obtain ⟨z,hz,hf⟩ := exists_notMem_null_integral_le h (joint_cool D ht hv)
    exact ⟨⟨z.2,(@not_not (Cool D z.2)).mp hz⟩,hf.trans (le_add_of_nonneg_right hs.le)⟩
  const _ := integrable_const _
  E_const _ := by simp
  add h k := h.add k
  E_add h k := integral_add h k
  neg h := h.neg
  E_neg _ := integral_neg _
  abs h := h.abs
  bid hp hq _ _ _ := ask_integrable _ _ _ _ hp hq measurable_snd _
  slide hp hq _ _ _ _ := mean_slide _ _ _ _ _ hp hq _ _ D hv ht

include ha

private lemma total (D : ι → Roof K S) (w : FlagSwitchEstimates) (b : ChargeScale ι) (A : Finset Test) :
    let f := fun i (z : (K →+* completedAt v) × Warm v (b.t i)) =>
      ∑ c ∈ A, |check (D i) m L c (b.step i) z.2|
    let μ := fun i => law (D i) hv (b.t_pos i)
    (∀ i, Integrable (f i) (μ i)) ∧
    Tendsto (fun i => ∫ z, f i z ∂(μ i)) b.U (𝓝 0) := by
  intro f μ
  let g := fun c i (z : (K →+* completedAt v) × Warm v (b.t i)) => |check (D i) m L c (b.step i) z.2|
  have h (c : Test) : (∀ i, Integrable (g c i) (μ i)) ∧
      Tendsto (fun i => ∫ z, g c i z ∂(μ i)) b.U (𝓝 0) := by
    obtain ⟨n,en,hn⟩ := exists_snowbank FiniteEdge.icicle (m.mood b) D (fun _ => c.1)
    have a : Here m.fire v := fun q => by simpa using m.norm q
    let y : Scope ι (profiles D) v := ⟨m,b,n,hn,fun i => purse (D i) hv m (b.t_pos i) (b.step_pos i)⟩
    have bridge : y.Bridge := by
      obtain ⟨k,hk⟩ := b.bounded
      have rat : ∀ᶠ i in b.U, b.t i ≤ k*b.step i := .of_forall fun i => (b.t_le i).trans (hk i)
      refine ⟨9*k, ?_⟩
      intro X z hz p q mat s
      obtain ⟨-, -, F, M, hf, hm, -, h⟩ :=
        (weighing_fin D hv (fun i => w.weighs (D i) v hv) hn rat mat (.zero ..) s m).real hz
      rw [tendsto_nhds_unique (y.loss_mean p q s (.zero ..)) (hf.sub hm)]
      exact sub_le_iff_le_add'.mpr h
    have hy := y.data bridge L (ha a) c.2
    rw [show y.n.side = _ from en] at hy
    exact ⟨fun i => (y.pay i).abs (hy.1 i),hy.2⟩
  have t := tendsto_finsetSum A (fun c _ => (h c).2)
  rw [Finset.sum_const_zero] at t
  exact ⟨fun i => integrable_finsetSum _ (fun c _ => (h c).1 i),
    t.congr fun i => (integral_finsetSum _ (fun c _ => (h c).1 i)).symm⟩

private def passes (A : Finset Test) (r s t : ℝ) : Set (Warm v t) :=
  {Q | Cool D Q ∧ ∑ c ∈ A, |check D m L c s Q| < r}

private lemma large (D : ι → Roof K S) (w : FlagSwitchEstimates) (b : ChargeScale ι) (A : Finset Test) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ i in b.U, ENNReal.ofReal (1-r) ≤
      mass (D i) hv (passes (D i) m L A r) (b.step i) (b.t_pos i) := by
  have h := total hv m L ha D w b A
  filter_upwards [h.2.eventually (ge_mem_nhds (mul_pos hr hr))] with i hi
  let μ := law (D i) hv (b.t_pos i)
  let S := @Prod.snd (K →+* completedAt v) _ ⁻¹' passes (D i) m L A r (b.step i) (b.t i)
  have e := (mul_meas_ge_le_integral_of_nonneg
    (.of_forall fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (h.1 i) r).trans hi
  have p : μ.real Sᶜ ≤ r := by
    refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)).trans
      ((mul_le_mul_iff_right₀ hr).mp e)
    exact (joint_cool (D i) _ hv).mono fun _ h k => le_of_not_gt fun g => k ⟨h,g⟩
  have t := measureReal_union_le (μ := μ) S Sᶜ
  rw [Set.union_compl_self,probReal_univ] at t
  exact ENNReal.ofReal_le_of_le_toReal
    (sub_le_iff_le_add.mpr (t.trans (add_le_add le_rfl p)))

local instance : Finite Side :=
  Finite.of_surjective (fun b : Bool => if b then Side.east else Side.west)
    (by rintro (_|_); exact ⟨true,rfl⟩; exact ⟨false,rfl⟩)

private lemma diagonal (w : FlagSwitchEstimates) :
    ∃ R : Roof K S → ∀ _s t : ℝ, Set (Warm v t),
      (∀ D s t, MeasurableSet (R D s t)) ∧
      (∀ D s t, ∀ Q ∈ R D s t, Cool D Q) ∧
      FullMass hv R ∧
      SafeSet m L R := by
  classical
  obtain ⟨A,hA⟩ := exists_seq_tendsto (atTop : Filter (Finset Test))
  obtain ⟨r,-,rp,hr⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one' ℝ)
  let P (D : Roof K S) s t n := ∀ ht : 0 < t, ENNReal.ofReal (1-r n) ≤
    mass D hv (passes D m L (A n) (r n)) s ht
  let N D s t := Nat.findGreatest (P D s t) ⌊s⁻¹⌋₊
  have hp {ι} (D : ι → Roof K S) (b : ChargeScale ι) n : ∀ᶠ i in b.U, P (D i) (b.step i) (b.t i) n :=
    (large hv m L ha D w b (A n) (rp n).1).mono fun _ h _ => h
  have tn {ι} (D : ι → Roof K S) (b : ChargeScale ι) : Tendsto (fun i => N (D i) (b.step i) (b.t i)) b.U atTop := by
    have hb := tendsto_nat_floor_atTop.comp (tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.mpr ⟨b.step_zero,.of_forall b.step_pos⟩))
    refine tendsto_atTop.mpr fun n => ?_
    filter_upwards [hb.eventually (eventually_ge_atTop n),hp D b n] with _ hi k
    exact Nat.le_findGreatest hi k
  refine ⟨fun D s t => passes D m L (A (N D s t)) (r (N D s t)) s t,
    ?_,fun _ _ _ _ h => h.1,?_,?_⟩
  · intro D s t
    exact (isClosed_cool D v t).measurableSet.inter (measurableSet_lt
      (Finset.measurable_fun_sum _ fun _ _ => (fine_measurable ..).norm) measurable_const)
  · intro ι D b
    have h := ENNReal.tendsto_ofReal (tendsto_const_nhds.sub (hr.comp (tn D b)) (a := 1))
    rw [sub_zero,ENNReal.ofReal_one] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
      ((hp D b 0).mono fun _ h => Nat.findGreatest_spec (Nat.zero_le _) h _)
      (.of_forall fun _ => prob_le_one)
  · intro ι D b c δ hδ
    filter_upwards [(hA.comp (tn D b)).eventually (eventually_finset_mem_atTop c),
      (hr.comp (tn D b)).eventually (gt_mem_nhds hδ)] with i hc hi Q hQ
    exact lt_of_le_of_lt (Finset.single_le_sum
      (f := fun d => |check (D i) m L d (b.step i) Q|) (fun _ _ => abs_nonneg _) hc)
      (hQ.2.trans hi)

omit ha [FiniteEdge] [ColdSwitchLaws] [Slate] in
private lemma FullMass.tends {R} (full : FullMass (K := K) hv R) (D : ι → Roof K S)
    (l : Filter ι) (s t : ι → ℝ)
    (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i)
    (hz : Tendsto s l (𝓝 0)) (hb : ∃ c, ∀ᶠ i in l, t i ≤ c * s i) :
    Tendsto (fun i => mass (D i) hv (R (D i)) (s i) (ht i)) l (𝓝 1) := by
  obtain ⟨c,hc⟩ := hb
  refine (tendsto_iff_ultrafilter ..).mpr fun u hu => ?_
  let k := max c 1
  have p : 1 ≤ k := le_max_right ..
  have hk : 0 < k := by positivity
  let g i := max (s i) (t i / k)
  have hg i : 0 < g i := lt_max_of_lt_left (hs i)
  have e : s =ᶠ[l] g :=
    hc.mono fun i h => (max_eq_left ((div_le_iff₀' hk).mpr (h.trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (hs i).le)))).symm
  let b : ChargeScale ι :=
    { U := u
      step := g
      t := t
      eps i := k * g i
      step_pos := hg
      step_le i := le_mul_of_one_le_left (hg i).le p
      t_pos := ht
      t_le _ := (div_le_iff₀' hk).mp (le_max_right ..)
      bounded := ⟨k, fun _ => le_rfl⟩
      eps_pos i := mul_pos hk (hg i)
      eps_zero := by simpa using ((hz.congr' e).mono_left hu).const_mul k }
  exact (full D b).congr' ((e.filter_mono hu).mono fun _ h => by beta_reduce; rw [h])

include m L

private lemma emits (w : FlagSwitchEstimates) : Nonempty (LocalPriceSelection K S v hv) := by
  obtain ⟨R,me,cool,full,safe⟩ := diagonal (K := K) hv m L ha w
  refine ⟨⟨R, cool _ _ _ _, me, FullMass.tends hv full, ?_⟩⟩
  intro ι D C arm success
  have ce : VaryingPriceBound D v C := by
    apply success.mono
    rintro i ⟨Q,h,hq⟩
    exact ⟨Q,cool _ _ _ _ h,hq⟩
  obtain ⟨n,k⟩ := lease_pair D arm ce
  apply (Trial.pass L (ha ce.here) k).mp
  intro c
  rw [Metric.tendsto_nhds]
  intro δ hδ
  filter_upwards [eventually_all.mpr (fun d => safe D C.toChargeScale (d,c) hδ),success]
    with i hi hg
  obtain ⟨Q,h,hq⟩ := hg
  rw [discrepancy_eq _ _ _ m _ _ hq,Real.dist_eq,sub_zero]
  exact hi _ Q h

omit m L ha

public lemma exists_localPriceSelection (ways : LocalPriceBounds) (bal : FlagSwitchEstimates) :
    Nonempty (LocalPriceSelection K S v hv) := by
  obtain ⟨m,-⟩ := ways.exactMount v
  obtain ⟨L,p,k⟩ := test_radix v
  let := Fact.mk p
  exact emits hv m L k bal

public theorem Optics.of_prerequisites (ways : LocalPriceBounds) (bal : FlagSwitchEstimates) :
    Optics where
  select {K _ _ _ _} D v hv := by
    obtain ⟨e⟩ := exists_localPriceSelection (K := K) hv ways bal
    exact ⟨⟨e.good D, e.cool, e.measurable D, e.mass (fun _ => D), e.flagTemplateLaws (fun _ => D)⟩⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
