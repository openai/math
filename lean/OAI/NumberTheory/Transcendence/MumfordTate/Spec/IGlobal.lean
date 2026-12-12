module

public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.IDefs
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.IInterpolation
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.IThin
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VShift
import OAI.NumberTheory.Transcendence.Groups.RationalPoint
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Topology.Algebra.MvPolynomial

/-! # Generic Hodge vectors: local to global

For a level locus on a clean patch:
* apply local CDK to the pullback;
* on a minimal, log-independent probe, find a candidate annihilated
  by all the nilpotent logarithms;
* propagate using analyticity of the untwisted Hodge condition.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec

open Filter Topology Set Matrix Metric
open scoped Matrix.Norms.Operator

namespace Patch.Obs

variable {m r : ℕ} {U : Set (E r)} {a : U} {n : Type} [DecidableEq n] [Fintype n]
  (X : Obs a n) {b : ℝ} {g : E m → E r} {J : Finset (Fin m)}

section tube

def partialQ (J : Finset (Fin m)) (z : E m) : E m :=
  fun i => if i ∈ J then qexp z i else z i

lemma partialQ_comp (J : Finset (Fin m)) (z : E m) :
    partialQ J (partialQ Jᶜ z) = qexp z := by
  funext i
  by_cases h : i ∈ J <;> simp [partialQ,qexp_apply,h]

lemma partialQ_step (J : Finset (Fin m)) (z : E m) (i : Fin m) :
    partialQ J (z + Pi.single i 1) =
      partialQ J z + if i ∈ J then 0 else Pi.single i 1 := by
  have h : qexp (z + Pi.single i 1) = qexp z :=
    qexp_eq_iff.mpr <| by
      intro j
      by_cases hj : j = i
      · exact ⟨1,by simp [hj]⟩
      · exact ⟨0,by simp [hj]⟩
  funext j
  unfold partialQ
  simp only [h,Pi.add_apply]
  by_cases hj : j = i
  · subst j; split_ifs <;> simp
  · split_ifs <;> simp [hj]

lemma analytic_partialQ (J : Finset (Fin m)) (z : E m) :
    AnalyticAt ℂ (partialQ J) z := by
  refine (analyticAt_pi_iff (f := fun i z => partialQ J z i)).mpr fun i => ?_
  let p : E m →L[ℂ] ℂ := ContinuousLinearMap.proj i
  by_cases h : i ∈ J
  · simp only [partialQ,ite_eq_left h]
    exact (p.analyticAt _).comp (analytic_qexp z)
  · simp only [partialQ,ite_eq_right h]
    exact p.analyticAt z

lemma convex_domain (J : Finset (Fin m)) : Convex ℝ (partialQ J ⁻¹' ball 0 1) := by
  have eq : partialQ J ⁻¹' ball 0 1 =
      univ.pi fun i => if i ∈ J then {z : ℂ | 0 < z.im} else ball 0 1 := by
    ext z
    rw [mem_preimage,mem_ball_zero_iff,pi_norm_lt_iff zero_lt_one,mem_univ_pi]
    refine forall_congr' fun i => ?_
    unfold partialQ
    split_ifs
    · rw [norm_qexp,Real.exp_lt_one_iff, neg_lt_zero,
          mul_pos_iff_of_pos_left (show 0 < 2 * Real.pi by positivity)]
      rfl
    · rw [mem_ball_zero_iff]
  rw [eq]
  refine convex_pi fun i _ => ?_
  split_ifs
  · exact convex_halfSpace_gt Complex.imCLM.isLinear 0
  exact convex_ball ..

lemma high_zero_iff (z : E m) : High 0 z ↔ qexp z ∈ ball 0 1 := by
  simp [high_iff]

lemma tube (hg : MapsTo g (disc J) U) (ha : AnalyticOnNhd ℂ g (disc J))
    (hne : ∃ z : E m, High 0 z ∧ g (qexp z) ∈ X.level b) :
    ∃ (T : Fin m → Mat n) (F : E m → Filtration n),
      X.B.Tube T F ∧
      (∀ i j k, ∃ a : ℤ, ↑a = T i j k) ∧
      (∀ i ∉ J, T i = 1) ∧
      (∀ z, High 0 z → X.B.Pure (F z)) ∧
      (∀ z, High 0 z → (g (qexp z) ∈ X.level b ↔ ∃ v, X.Candidate b v ∧ v ∈ F z 0)) := by
  let D := partialQ J ⁻¹' ball 0 1
  have hDo : IsOpen D := isOpen_ball.preimage
    (continuous_iff_continuousAt.mpr fun z => (analytic_partialQ J z).continuousAt)
  have hdisc : MapsTo (partialQ J) D (disc J) := by
    refine fun z hz => ⟨hz,fun i hi => ?_⟩
    rw [partialQ, ite_eq_left hi, qexp_apply]
    exact Complex.exp_ne_zero _
  have lift z (hz : High 0 z) : partialQ Jᶜ z ∈ D := by
    simpa only [D, mem_preimage, partialQ_comp] using (high_zero_iff z).mp hz
  let e (i : Fin m) : E m := if i ∈ J then Pi.single i 1 else 0
  have he (z) (hz : z ∈ D) (i) :
      z + e i ∈ D ∧ (g ∘ partialQ J) (z + e i) = (g ∘ partialQ J) z := by
    have eq : partialQ J (z + e i) = partialQ J z := by
      by_cases h : i ∈ J <;> simp [e,h,partialQ_step]
    unfold D
    rw [mem_preimage, Function.comp_apply, eq]
    exact ⟨hz,rfl⟩
  obtain ⟨z,hz,hgz⟩ := hne
  obtain ⟨F,T,h⟩ := X.develop hDo (convex_domain J) (hg.comp hdisc)
    (ha.comp (fun z _ => analytic_partialQ J z) hdisc) e he (b := b)
    ⟨_,lift z hz,by simpa only [Function.comp_apply,partialQ_comp]⟩
  refine ⟨T,fun z => F (partialQ Jᶜ z), ?_,h.integral,
    fun i hi => h.trivial i (ite_eq_right hi),fun z hz => h.pure _ (lift z hz), ?_⟩
  · refine ⟨h.isom,h.comm,fun z hz => (h.pure _ (lift z hz)).positive,
      fun z hz => (h.horiz _ (lift z hz)).comp (analytic_partialQ _ _),?_⟩
    intro z hz i
    simpa only [partialQ_step,Finset.mem_compl,ite_not,e] using h.step _ (lift z hz) i
  · intro z hz
    simpa only [Function.comp_apply,partialQ_comp] using h.lvl _ (lift z hz) b

end tube

open Groups

variable {S : Type} {L : Ultrafilter S} {y : Probe L m}
  {N : Fin m → Mat n} {F G : E m → Filtration n} {v : n → ℂ}

variable {X} in
lemma annihilator (hy : y.Min) (hr : y.Reduced J)
    (hN : ∀ i, IsRationalPoint ℚ (N i)) (hsupport : ∀ i ∉ J, N i = 0)
    {z : S → E m} (hz : ∀ᶠ s in L, y s = qexp (z s)) (hv : X.Candidate b v)
    {c : ℝ} (hc : ∀ᶠ s in L, ‖pencil N (z s) *ᵥ v‖ ≤ c)
    (i) : N i *ᵥ v = 0 := by
  have rv : IsRationalPoint ℚ v := by
    refine isRationalPoint_pi_iff.mpr fun j => isRationalPoint_iff.mpr ?_
    obtain ⟨k,hk⟩ := hv.integral j
    exact ⟨k, by rw [map_intCast, hk]⟩
  have rat j : IsRationalPoint ℚ (N j *ᵥ v) := by
    intro σ hσ
    rw [twist_matrix_mulVec,hN j σ hσ,rv σ hσ]
  ext l
  have coeff j : ∃ q : ℚ, ↑q = (N j *ᵥ v) l := by
    simpa using isRationalPoint_iff.mp (isRationalPoint_pi_iff.mp (rat j) l)
  choose q hq using coeff
  rw [← hq, Pi.zero_apply, Rat.cast_eq_zero]
  refine hr.log_indep hy (z := z) (α := 2 * Real.pi * Complex.I)
    (hz.mono fun _ h j => congrFun h j) ?_ (c := c) ?_ i
  · intro j hj
    simpa [hsupport j hj] using hq j
  · filter_upwards [hc] with s hs
    simpa only [pencil, sum_mulVec, Finset.sum_apply, smul_mulVec,
      Pi.smul_apply, smul_eq_mul, hq] using (norm_le_pi_norm _ l).trans hs

lemma finite_candidate (b c : ℝ) :
    {v | X.Candidate b v ∧ ‖v‖ ≤ c}.Finite := by
  refine ((isCompact_closedBall (0 : n → ℤ) c).finite_of_discrete.image
    (fun k i => (k i : ℂ))).subset ?_
  rintro v ⟨hv,h⟩
  choose k hk using hv.integral
  refine ⟨k,?_,funext hk⟩
  rw [mem_closedBall_zero_iff,pi_norm_le_iff_of_nonneg ((norm_nonneg v).trans h)]
  intro i
  have := (norm_le_pi_norm _ i).trans h
  rw [← hk] at this
  simpa [Int.norm_eq_abs] using this

variable {B : Pairing n} {z : S → E m}

lemma shift_fix (h : B.Logs N) (hv : ∀ i, N i *ᵥ v = 0) (z) :
    shift N z *ᵥ v = v := by
  cases isEmpty_or_nonempty n
  · exact Subsingleton.elim ..
  have : pencil N z *ᵥ v = 0 := by simp [pencil,sum_mulVec,smul_mulVec,hv]
  rw [h.shift_eq_sum,sum_mulVec,Finset.sum_eq_single_of_mem 0
    (Finset.mem_range.mpr Fintype.card_pos)]
  · simp
  · rintro (_|k) _ hk
    · exact (hk rfl).elim
    · rw [smul_mulVec,pow_succ,← mulVec_mulVec,this,mulVec_zero,smul_zero]

/-- Propagate Hodge condition from the probe by the analytic extension. -/
lemma spread (hc : B.Corner N G)
    (he : ∀ᶠ z in deep (Fin m), F z = push (shift N z) (G (qexp z)))
    (hy : y.Min) (hz : ∀ᶠ s in L, y s = qexp (z s))
    (hv : ∀ i, N i *ᵥ v = 0) (h : ∀ᶠ s in L, v ∈ F (z s) 0) :
    ∀ᶠ z in deep (Fin m), v ∈ F z 0 := by
  obtain ⟨R,a,proj⟩ := hc.framed
  let f q := (R q 0) *ᵥ v - v
  have af : AnalyticAt ℂ f 0 := by
    let e : Mat n →L[ℂ] n → ℂ := ((mulVecBilin ℂ ℂ).flip v).toContinuousLinearMap
    exact ((e.analyticAt _).comp (a 0)).sub analyticAt_const
  have criterion : ∀ᶠ z in deep (Fin m), v ∈ F z 0 ↔ f (qexp z) = 0 := by
    filter_upwards [he,tendsto_qexp.eventually proj] with z he hp
    unfold f
    rw [he,sub_eq_zero,← (hp 0).mem_iff,← mulVec_mem_push_iff (F := G _) (shift_unit N z),
      shift_fix hc.toLogs hv]
  have tz : Tendsto z L (deep (Fin m)) := tendsto_comap_iff.mpr (y.tendsto.congr' hz)
  have probe : ∀ᶠ s in L, f (y s) = 0 := by
    filter_upwards [h,hz,tz.eventually criterion] with s hs hs' hi
    rw [hs',← hi]; exact hs
  have zero i : ∀ᶠ q in 𝓝 0, f q i = 0 :=
    hy.generic ((analyticAt_pi_iff (f := fun i q => f q i)).mp af i)
      (probe.mono fun _ h => congrFun h i)
  filter_upwards [criterion,tendsto_qexp.eventually (eventually_all.mpr zero)] with z hz hz'
  exact hz.mpr (funext hz')

lemma capture {P : E m → Prop}
    (hy : y.Min) (hr : y.Reduced J)
    (hN : ∀ i, IsRationalPoint ℚ (N i)) (hsupport : ∀ i ∉ J, N i = 0)
    (hc : X.B.Corner N G)
    (he : ∀ᶠ z in deep (Fin m), F z = push (shift N z) (G (qexp z)))
    (hb : X.B.ClassBound N F)
    (hl : ∀ᶠ z in deep (Fin m), P (qexp z) ↔ ∃ v, X.Candidate b v ∧ v ∈ F z 0)
    (hp : ∀ᶠ s in L, P (y s)) :
    ∀ᶠ q in 𝓝 0, Star .univ q → P q := by
  choose! z hz hs using fun s (h : Star .univ (y s)) => exists_qexp (fun i => h i (Finset.mem_univ _))
  have hz' := (hy.star _).mono fun s h => (hz s h).symm
  have tz : Tendsto z L (deep (Fin m)) := tendsto_comap_iff.mpr (y.tendsto.congr' hz')
  obtain ⟨c,bound⟩ := hb b
  have h : ∀ᶠ s in L, ∃ v ∈ {v | X.Candidate b v ∧ ‖v‖ ≤ c},
      v ∈ F (z s) 0 ∧ ‖pencil N (z s) *ᵥ v‖ ≤ c := by
    filter_upwards [hy.star .univ,hp,tz.eventually hl,tz.eventually bound] with s h hp hl hb
    obtain ⟨v,hv,hf⟩ := hl.mp ((hz s h).symm ▸ hp)
    have bd := hb (hs s h) _ hf hv.integral hv.le
    exact ⟨v,⟨hv,bd.1⟩,hf,bd.2⟩
  rw [Ultrafilter.eventually_exists_mem_iff (X.finite_candidate b c)] at h
  obtain ⟨v,⟨hv,-⟩,h⟩ := h
  have ann := annihilator hy hr hN hsupport hz' hv (c := c) (h.mono fun _ => And.right)
  have prop := spread hc he hy hz' ann (h.mono fun _ => And.left)
  filter_upwards [eventually_comap.mp (hl.and prop)] with q hq hq'
  obtain ⟨w,rfl,-⟩ := exists_qexp (fun i => hq' i (Finset.mem_univ _))
  exact (hq w rfl).1.mpr ⟨v,hv,(hq w rfl).2⟩

lemma star_of_power {P : E m → Prop} {k : ℕ} (hk : 0 < k)
    (h : ∀ᶠ q in 𝓝 0, Star .univ q → P (power (fun _ => hk) q)) :
    ∀ᶠ q in 𝓝 0, Star .univ q → P q := by
  have : NeZero k := ⟨hk.ne'⟩
  have hq := Complex.isOpenQuotientMap_pow k
  have ho : IsOpenMap (power (fun _ : Fin m => hk)) :=
    IsOpenMap.piMap (fun _ => hq.isOpenMap) (.of_forall fun _ => hq.surjective)
  have nbd := ho.image_mem_nhds h
  rw [Chart.zero] at nbd
  filter_upwards [nbd]
  rintro _ ⟨q,hq,rfl⟩ hs
  exact hq (fun i hi h0 => hs i hi (by rw [power_apply, h0, zero_pow hk.ne']))

lemma fills (localCDK : LocalCDK) : Fills U (X.level b) := by
  intro S L m y J g hy hr ha hg h
  have hne : ∃ z : E m, High 0 z ∧ g (qexp z) ∈ X.level b := by
    obtain ⟨s,hs,star,small⟩ := (h.and ((hy.star .univ).and
      (y.tendsto.eventually (ball_mem_nhds _ zero_lt_one)))).exists
    obtain ⟨z,hz,-⟩ := exists_qexp (fun i => star i (Finset.mem_univ _))
    exact ⟨z, by rw [high_zero_iff,hz]; exact small, by rw [hz]; exact hs⟩
  obtain ⟨T,F,ht,int,triv,p,lev⟩ := X.tube hg ha hne
  obtain ⟨k,N,G,hk,rat,supp,-,hc,he,hb⟩ := localCDK X.B T F ht X.rat int p
  obtain ⟨w,hw⟩ := refine_power y (fun _ => hk)
  refine star_of_power (P := fun q => g q ∈ X.level b) hk <|
    X.capture (b := b) (hy.dom hw) (hr.dom hw (preserves_power _)) rat
      (fun i hi => supp i (triv i hi)) hc he hb ?_ ?_
  · filter_upwards [eventually_high 0] with z hz
    have eq : power (fun _ => hk) (qexp z) = qexp ((k : ℂ) • z) := by
      funext i
      rw [power_apply,qexp_apply,qexp_apply,← Complex.exp_nat_mul,Pi.smul_apply,
        smul_eq_mul,mul_left_comm (k : ℂ)]
    rw [eq]
    refine lev _ (fun i => ?_)
    simpa using mul_pos (show (0:ℝ) < k by exact_mod_cast hk) (hz i)
  · filter_upwards [hw.eq,h] with s eq h
    rw [eq]; exact h

end Patch.Obs

open Patch

public theorem GlobalCDK.assemblyStep : LocalCDK → GlobalCDK := by
  intro loc r f a n _ _ X
  have hopen : IsOpen (baseOpen f) := isOpen_ne_fun f.continuous_eval continuous_const
  choose p nz van using fun i : ℕ => interpolate f (Z := X.level i)
    (fun _ ⟨hx,_⟩ => hx) (X.level_thin hopen) (X.fills loc)
  refine ⟨p,nz,?_⟩
  intro x hx γ v hrat h
  by_contra hnp
  choose q hq using hrat
  obtain ⟨d,hd,k,hk⟩ := clear_denoms q
  let w := (d : ℂ) • v
  obtain ⟨i,hi⟩ := exists_nat_ge (star w ⬝ᵥ X.B.Q *ᵥ w).re
  refine hx i <| van i _ ⟨x.property,γ,w,⟨?_,hi,?_⟩,Submodule.smul_mem _ _ h⟩
  · exact fun j => ⟨k j,by rw [hk,hq]; rfl⟩
  exact fun hp => hnp (fun y δ => (Submodule.smul_mem_iff _ hd).mp (hp y δ))

end OAI.NumberTheory.Transcendence.MumfordTate.Spec
