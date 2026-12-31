module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Paint
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Approximation of window images

Use Lusin approximation (via inner regularity on the graph) and lattice
Stone–Weierstrass to approximate the energy by PL fees. Cut down by barriers
at both ends of the minimal band.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

open Analysis.Langlands.Square Filter Topology _root_.MeasureTheory Set

private lemma pl_D_sub (u : ℂ) : IsPL (fun z => D (z - u)) := by
  simp only [D, Complex.sub_re, Complex.sub_im]
  exact ((IsPL.linear Complex.reLm).sub (.const _)).abs.max
    ((IsPL.linear Complex.imLm).sub (.const _)).abs

private lemma sw {X : Type} [TopologicalSpace X] [CompactSpace X]
    {p : X → ℂ} (hc : Continuous p) (hi : p.Injective)
    (g : C(X, ℝ)) {ε : ℝ} (he : 0 < ε) :
    ∃ f : ℂ → ℝ, IsPL f ∧ ∀ x, dist (f (p x)) (g x) < ε := by
  let L : Set C(X, ℝ) := {v | ∃ f, IsPL f ∧ ∀ x, v x = f (p x)}
  suffices h : closure L = ⊤ by
    obtain ⟨v,⟨f,hf,hv⟩,hd⟩ := Metric.mem_closure_iff.mp
      (show g ∈ closure L by rw [h]; trivial) _ he
    refine ⟨f,hf,fun x => ?_⟩
    rw [← hv, dist_comm]
    exact lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist _) hd
  apply ContinuousMap.sublattice_closure_eq_top
  · exact ⟨0,0,.zero,fun _ => rfl⟩
  · rintro v ⟨_,hf,hv⟩ w ⟨_,hk,hw⟩
    exact ⟨_,hf.min hk, fun x => congrArg₂ min (hv x) (hw x)⟩
  · rintro v ⟨_,hf,hv⟩ w ⟨_,hk,hw⟩
    exact ⟨_,hf.max hk, fun x => congrArg₂ max (hv x) (hw x)⟩
  · intro v x y
    let r := (v y - v x) / D (p y - p x)
    let f (z : ℂ) := v x + r * D (z - p x)
    have hf : IsPL f := (IsPL.const _).add ((pl_D_sub _).const_mul _)
    have hcf : Continuous f := by unfold f; fun_prop
    refine ⟨⟨_, hcf.comp hc⟩, ⟨_,hf,fun _ => rfl⟩, ?_, ?_⟩
    · change f (p x) = _
      simp [f]
    · change f (p y) = _
      obtain rfl | hne := eq_or_ne y x
      · simp [f]
      · have := (D_pos (sub_ne_zero.mpr (hi.ne hne))).ne'
        simp [f,r,this]

private lemma aePL {g : Image} (hm : AEMeasurable g rays) :
    ∃ f : ℕ → ℂ → ℝ, (∀ n, IsPL (f n)) ∧
      ∀ᵐ x ∂rays, Tendsto (fun n => f n (coord x)) atTop (𝓝 (g x)) := by
  obtain ⟨ν,hν,ab,-⟩ := exists_isFiniteMeasure_absolutelyContinuous rays
  obtain ⟨G,hG,he⟩ := hm
  let Y (x : Xi) := (x,G x)
  let μ := ν.map Y
  have hY : Measure.QuasiMeasurePreserving Y ν μ :=
    ⟨measurable_id.prodMk hG, .rfl⟩
  let S : Set (Xi × ℝ) := {x | x.1.1 ∈ arcOpen} ∩ {x | x.2 = G x.1}
  have hs : MeasurableSet S :=
    (isOpen_arcOpen.measurableSet.preimage (measurable_fst.comp measurable_fst)).inter
      (measurableSet_eq_fun measurable_snd (hG.comp measurable_fst))
  obtain ⟨e,ep,es⟩ := ENNReal.exists_pos_sum_of_countable ENNReal.top_ne_zero ℕ
  choose K hK hc hμ using fun n =>
    hs.exists_isCompact_sdiff_lt (measure_ne_top μ _) (ENNReal.coe_pos.mpr (ep n)).ne'
  have hae : ∀ᵐ x ∂rays, ∀ᶠ n in atTop, Y x ∉ S \ K n :=
    ab.ae_le (hY.ae (ae_eventually_notMem
      ((ENNReal.tsum_le_tsum fun n => (hμ n).le).trans_lt es).ne))
  let p (x : Xi × ℝ) := coord x.1
  have hp : Continuous p := continuous_coord.comp continuous_fst
  have hi : InjOn p S := by
    rintro ⟨x,t⟩ ⟨hx,h⟩ ⟨y,u⟩ ⟨hy,k⟩ e
    change t = G x at h
    change u = G y at k
    have hxy : (x.1, radius x) = (y.1, radius y) := by
      refine injOn_ray ?_ ?_ ?_
      · exact ⟨hx,radius_pos x⟩
      · exact ⟨hy,radius_pos y⟩
      · exact e
    have hxy' : x = y := by simpa [radius, Prod.ext_iff] using hxy
    rw [h,k,hxy']
  obtain ⟨ε,-,hε,h0⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hc' (n) := isCompact_iff_compactSpace.mp (hc n)
  choose f hf hd using fun n =>
    sw (hp.comp continuous_subtype_val) ((hi.mono (hK n)).injective)
      ⟨_,continuous_snd.comp continuous_subtype_val⟩ (hε n)
  refine ⟨f,hf,?_⟩
  filter_upwards [hae,he,ae_rays] with x hx hg hopen
  rw [hg]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
  filter_upwards [hx] with n hn
  have hk : Y x ∈ K n := by_contradiction (fun z => hn ⟨⟨hopen,rfl⟩,z⟩)
  rw [← dist_eq_norm]
  exact (hd n ⟨_,hk⟩).le

private lemma least {p : Xi → Prop} (hp : ∃ᶠ x in ae rays, p x)
    (g : Xi → ℝ) {a b : ℝ}
    (h : ∀ᵐ x ∂rays, p x → g x ∈ Icc a b) :
    ∃ t, (∀ᵐ x ∂rays, p x → g x ≤ t) ∧
      ∀ c, (∀ᵐ x ∂rays, p x → g x ≤ c) → t ≤ c := by
  let S := {t | ∀ᵐ x ∂rays, p x → g x ≤ t}
  have ne : S.Nonempty := ⟨b,h.mono fun _ hx hp => (hx hp).2⟩
  have bd : BddBelow S := by
    refine ⟨a,fun t ht => ?_⟩
    obtain ⟨_,q,r,s⟩ := (hp.and_eventually (h.and ht)).exists
    exact (r q).1.trans (s q)
  refine ⟨sInf S,?_,fun _ => csInf_le bd⟩
  obtain ⟨u,-,hu,huS⟩ := exists_seq_tendsto_sInf ne bd
  filter_upwards [ae_all_iff.mpr huS] with x hx hp
  exact ge_of_tendsto' hu fun n => hx n hp

public lemma Frame.paint_ok {g : Image} (hg : Frame g) : Paint g (paint g) := by
  unfold paint
  apply Classical.epsilon_spec
  have : NeZero rays := by
    have h : rays univ ≠ 0 := by rw [rays, ← univ_prod_univ, Measure.prod_prod]; simp
    exact ⟨fun z => h (by rw [z]; rfl)⟩
  let v (x : Xi) := radius x * g x
  have hn := hg.nonneg
  have vn : ∀ᵐ x ∂rays, 0 ≤ v x :=
    hn.mono fun x hx => mul_nonneg (radius_pos x).le hx
  have tp {t} (ht : TopLE g t) : 0 ≤ t := by
    obtain ⟨_,hx,h⟩ := (hn.and ht).exists
    exact hx.trans h
  have mp {m} (hm : EnergyLE g m) : 0 ≤ m := by
    obtain ⟨_,hx,h⟩ := (vn.and hm).exists
    exact hx.trans h
  by_cases h0 : ∀ᵐ x ∂rays, g x = 0
  · refine ⟨fun _ => 0,?_,⟨0,by simp⟩,fun _ _ => .zero (Real.exp_pos _) _,
      fun ht _ _ => mul_nonneg (tp ht) (D_nonneg _), fun hm _ _ => mp hm⟩
    filter_upwards [h0] with x hx
    simp [hx,shadow]
  have hp : ∃ᶠ x in ae rays, g x ≠ 0 := not_eventually.mp h0
  have aux (f : Xi → ℝ) (b : ℝ) (h : ∀ᵐ x ∂rays, f x ∈ Icc 0 b) :
      ∃ c, (∀ᵐ x ∂rays, f x ≤ c) ∧ ∀ d, (∀ᵐ x ∂rays, f x ≤ d) → c ≤ d := by
    simpa using least (p := fun _ => True) (by simp [NeZero.ne rays]) f (h.mono fun _ h _ => h)
  obtain ⟨t,ht,ut⟩ := aux g (lpNorm g ⊤ rays) (by
    filter_upwards [hn, ae_le_lpNorm_exponent_top hg.reg] with x hx h
    exact ⟨hx,le_trans (le_abs_self _) h⟩)
  obtain ⟨a,b,hab⟩ := hg.support
  obtain ⟨m,hm,um⟩ := aux v (Real.exp (-a) * t) (by
    filter_upwards [vn,hab,ht] with x hv hx ht'
    refine ⟨hv,?_⟩
    unfold v
    by_cases hz : g x = 0
    · rw [hz,mul_zero]
      exact mul_nonneg (Real.exp_pos _).le (tp ht)
    exact mul_le_mul_of_nonneg_left ht' (radius_pos x).le |>.trans
      (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (neg_le_neg (hx hz).1)) (tp ht)))
  obtain ⟨r,hr,ur⟩ := least hp (fun x => -x.2) (a := -b) (b := -a)
    (hab.mono fun _ h hz => ⟨neg_le_neg (h hz).2,neg_le_neg (h hz).1⟩)
  obtain ⟨s,hs,us⟩ := least hp Prod.snd hab
  obtain ⟨f,hf,hc⟩ := aePL (g := v)
    (continuous_radius.measurable.aemeasurable.mul hg.reg.aestronglyMeasurable.aemeasurable)
  let u (z : ℂ) := min (D z - Real.exp (-s)) (Real.exp r - D z)
  let F (n : ℕ) (z : ℂ) :=
    min (max (min (f n z) ((n:ℝ) * u z)) 0) (min m (t * D z))
  have F0 (n z) : 0 ≤ F n z :=
    le_min (le_max_right ..)
      (le_min (mp hm) (mul_nonneg (tp ht) (D_nonneg _)))
  have Ft (n z) : F n z ≤ t * D z := min_le_of_right_le (min_le_right ..)
  have Fm (n z) : F n z ≤ m := min_le_of_right_le (min_le_left ..)
  refine ⟨F,?_,⟨t,Ft⟩,?_, fun h n z => (Ft n z).trans
    (mul_le_mul_of_nonneg_right (ut _ h) (D_nonneg _)),
    fun h n z => (Fm n z).trans (um _ h)⟩
  · have avoids (d : ℝ) : ∀ᵐ x ∂rays, x.2 ≠ d :=
      (Measure.quasiMeasurePreserving_snd (μ := ω)).ae
        (show ∀ᵐ x ∂volume, x ≠ d by simp [ae_iff])
    filter_upwards [D_coord_ae,hc,vn,ht,hm,hr,hs,avoids (-r),avoids s]
      with x e tend v0 vt vm hx kx xr xs
    suffices h : Tendsto (fun n => F n (coord x)) atTop (𝓝 (v x)) by
      have := h.div_const (radius x)
      simpa [shadow,v,(radius_pos x).ne'] using this
    have hmax := tend.max (tendsto_const_nhds (x := 0))
    rw [max_eq_left v0] at hmax
    by_cases hz : g x = 0
    · have h0 : v x = 0 := by simp [v,hz]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le
        (show Tendsto (fun _ => 0) atTop (𝓝 (v x)) from h0.symm ▸ tendsto_const_nhds)
        hmax (fun n => F0 n _) fun n =>
          min_le_of_left_le (max_le_max (min_le_left ..) le_rfl)
    have hu : 0 < u (coord x) := by
      simp [u,e,radius]
      exact ⟨(kx hz).lt_of_ne xs, (hx hz).lt_of_ne (fun h => xr (by rw [← h,neg_neg]))⟩
    have hlim := tendsto_natCast_atTop_atTop.atTop_mul_const hu
    have hmin := hmax.min (tendsto_const_nhds (x := min m (t * D (coord x))))
    have hv : v x ≤ t * D (coord x) := by
      rw [e,mul_comm]
      exact mul_le_mul_of_nonneg_left vt (radius_pos x).le
    rw [min_eq_left (le_min vm hv)] at hmin
    apply hmin.congr'
    filter_upwards [tend.eventually (ge_mem_nhds (show v x < v x + 1 by linarith)),
      hlim.eventually (eventually_ge_atTop (v x + 1))] with n hn hn'
    unfold F
    rw [min_eq_left (le_trans hn hn')]
  · intro a b h n
    refine ⟨Real.exp_pos _,?_,F0 n,?_⟩
    · have hd : IsPL D := by simpa using pl_D_sub 0
      have hu : IsPL u := (hd.sub (.const _)).min ((IsPL.const _).sub hd)
      exact (((hf n).min (hu.const_mul _)).max (.const _)).min
        ((IsPL.const _).min (hd.const_mul _))
    · have hra : r ≤ -a := ur _ (h.mono fun _ h hz => neg_le_neg (h hz).1)
      have hsb : s ≤ b := us _ (h.mono fun _ h hz => (h hz).2)
      intro z hz
      simp [F] at hz
      have hu := pos_of_mul_pos_right hz.1.2 (Nat.cast_nonneg n)
      simp [u] at hu
      exact ⟨(Real.exp_le_exp.mpr (neg_le_neg hsb)).trans_lt hu.1,
        hu.2.trans_le (Real.exp_le_exp.mpr hra)⟩

public lemma paint_zero (n : ℕ) : paint 0 n = 0 := by
  have h := frame_zero.paint_ok
  have hf := h.band (inBand_zero (Set.Icc 0 0)) n
  funext x
  exact le_antisymm (h.energy (energyLE_zero le_rfl) n x) (hf.nonneg x)

end OAI.NumberTheory.Langlands.WeightMonodromy.MT
