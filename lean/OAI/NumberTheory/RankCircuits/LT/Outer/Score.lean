module

public import OAI.NumberTheory.RankCircuits.LT.Outer.Band
public import OAI.NumberTheory.RankCircuits.XL.Seed.Load

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Outer

open Nat (Primes)
open XL Filter

open Real Finset Topology Seed

private lemma geo {α : Type} (f X : α → ℝ) (V : Finset α)
    (fp : ∀ a, 0 ≤ f a) (Xp : ∀ a, 0 < X a) {c C : ℝ} (hc : 1 < c)
    (b : ∀ x, 0 < x → ∀ W : Finset α, W ⊆ V →
      (∀ a ∈ W, X a ∈ Set.Ico x (c*x)) → ∑ a ∈ W, f a ≤ C)
    {s : ℝ} (hs : s < 0) (x : ℝ) (hx : 0 < x) (lo : ∀ a ∈ V, x ≤ X a) :
    (∑ a ∈ V, f a * X a ^ s) * (1 - c^s) ≤ C * x^s := by
  classical
  induction V using Finset.strongInductionOn generalizing x with
  | _ V ih =>
  have cp : 0 ≤ C := by simpa using b x hx ∅ (by simp) (by simp)
  obtain rfl | ne := V.eq_empty_or_nonempty
  · simp; positivity
  obtain ⟨a,ha,m⟩ := V.exists_min_image X ne
  have hsub : 0 ≤ 1-c^s := sub_nonneg.mpr (rpow_le_one_of_one_le_of_nonpos hc.le hs.le)
  have c' : 0 < c := by linarith
  rw [← sum_filter_add_sum_filter_not V (fun a' => X a' < c*X a), add_mul]
  calc
    _ ≤ C*X a^s*(1-c^s) + C*(c*X a)^s := by
      apply add_le_add
      · refine mul_le_mul_of_nonneg_right ?_ hsub
        refine le_trans ?_ (mul_le_mul_of_nonneg_right
          (b _ (Xp a) _ (filter_subset (fun r => X r < c*X a) V) ?_) (rpow_nonneg (Xp a).le s))

        · rw [sum_mul]
          exact sum_le_sum fun a' ha' => mul_le_mul_of_nonneg_left
            (rpow_le_rpow_of_nonpos (Xp a) (m _ (mem_filter.mp ha').1) hs.le) (fp _)
        · exact fun a' ha' => ⟨m _ (mem_filter.mp ha').1,(mem_filter.mp ha').2⟩
      · apply ih
        · exact ⟨filter_subset ..,fun h =>
            (mem_filter.mp (h ha)).2 (lt_mul_of_one_lt_left (Xp a) hc)⟩
        · exact fun y yp W h => b y yp W (h.trans (filter_subset ..))
        · exact mul_pos c' (Xp _)
        · exact fun _ ha' => le_of_not_gt (mem_filter.mp ha').2
    _ = C*X a^s := by rw [mul_rpow c'.le (Xp a).le]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hx (lo a ha) hs.le) cp

variable {t : Primes → ℂ} {S : Set Primes}

private lemma Band.euler (h : Band t S) :
    ∃ c : ℝ, 1 < c ∧ ∃ C : ℝ, ∀ x : ℝ, 1 < x → ∀ V : Finset Primes,
      (∀ q ∈ V, q ∈ S) →
      (∏ q ∈ V, (1 + ‖t q‖^2 * (q:ℝ)^(-x))) * (1-c^(1-x)) ≤ C := by
  obtain ⟨c,hc,C,b⟩ := h
  refine ⟨c,hc,C,fun x hx V hV => ?_⟩
  have Q (q : Primes) : (0:ℝ) < q := by exact_mod_cast q.prop.pos
  have a := geo (fun s => ∏ q ∈ s, ‖t q‖^2 / (q:ℝ)) (fun s => ∏ q ∈ s, (q:ℝ)) V.powerset
    (fun _ => prod_nonneg fun q _ => div_nonneg (sq_nonneg _) (Q q).le)
    (fun _ => prod_pos fun q _ => Q q)
    hc (fun y yp W w r => b y yp W fun s hs =>
      ⟨fun q hq => hV q (mem_powerset.mp (w hs) hq),r s hs⟩)
    (sub_neg.mpr hx) 1 one_pos (fun _ _ => one_le_prod₀ (by
      intro q _; exact_mod_cast q.prop.one_lt.le))
  rw [prod_one_add]
  rw [one_rpow,mul_one] at a
  convert a using 2
  apply sum_congr rfl
  intro s _
  rw [← Real.finsetProd_rpow _ _ (fun q _ => (Q q).le), ← prod_mul_distrib]
  exact prod_congr rfl fun q _ => by
    rw [sub_eq_add_neg,Real.rpow_add (Q q),Real.rpow_one]; field_simp [(Q q).ne']

open OAI.NumberTheory.RankCircuits.DirSeries

private lemma growth {E : Echo} {z : ℂ} (h : E.Load z) (hz : 1 < z.re) :
    Tendsto (fun x : ℝ => Real.exp (total E.logWt x).re * (x-1)) (𝓝[>] 1) atTop := by
  obtain ⟨d,d1,dz⟩ := exists_between hz
  have ev : ∀ᶠ x : ℝ in 𝓝[>] 1, d < (x-1)*(E.slope x).re := by
    unfold Echo.Load at h
    simpa using ((Complex.continuous_re.tendsto z).comp h).eventually (lt_mem_nhds dz)
  obtain ⟨b,b1,bh⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp ev
  let g (x : ℝ) := (total E.logWt x).re + d * log (x-1)
  have der (x : ℝ) (hx : x ∈ Set.Ioc 1 b) :
      HasDerivAt g (-(E.slope x).re + d/(x-1)) x := by
    obtain ⟨_,l,r⟩ := exists_between hx.1
    have D : HasDerivAt (total E.logWt) (-E.slope x) x := (E.log_abs l).hasDerivAt r
    apply HasDerivAt.add
    · simpa using D.real_of_complex
    · simpa [div_eq_mul_inv] using
        (((hasDerivAt_id' x).sub_const 1).log (sub_ne_zero.mpr hx.1.ne')).const_mul d
  have anti : AntitoneOn g (Set.Ioc 1 b) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc ..)
      (fun x m => (der x m).continuousAt.continuousWithinAt)
      (fun x m => (der x (interior_subset m)).hasDerivWithinAt) ?_
    intro x m
    replace m := interior_subset m
    rw [neg_add_nonpos_iff, div_le_iff₀ (sub_pos.mpr m.1), mul_comm]
    exact (bh m).le

  have u : Tendsto (fun x : ℝ => g b - (d-1)*log (x-1)) (𝓝[>] 1) atTop := by
    have t : Tendsto (fun x : ℝ => x-1) (𝓝[>] 1) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by
        rw [← sub_self (1:ℝ)]; exact tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_id.sub_const _)
        , eventually_mem_nhdsWithin.mono (fun x (hx : (1:ℝ) < x) => sub_pos.mpr hx)⟩
    simp_rw [sub_eq_add_neg (g b)]
    apply tendsto_const_nhds.add_atTop
    exact tendsto_neg_atTop_iff.mpr ((tendsto_log_nhdsGT_zero.comp t).const_mul_atBot (by linarith))
  refine tendsto_atTop_mono' _ ?_ (Real.tendsto_exp_atTop.comp u)
  filter_upwards [Ioc_mem_nhdsGT b1] with x hx
  rw [Function.comp_apply, ← Real.exp_log (sub_pos.mpr hx.1), ← Real.exp_add,
    Real.exp_le_exp, Real.log_exp]
  have a := anti hx ⟨b1,le_rfl⟩ hx.2
  unfold g at *
  linarith

private lemma Band.product (band : Band t S) {E : Echo} {z : ℂ} (h : E.Load z)
    (sup : ∀ q : PP, E q ≠ 0 → q.1 ∈ S ∧ q.2 = 1)
    (step : ∀ p : Primes, ∀ x : ℝ, 1 < x →
      Real.exp ((E (p,1)).re * (p:ℝ)^(-x)) ≤ 1 + ‖t p‖^2 * (p:ℝ)^(-x)) :
    z.re ≤ 1 := by
  classical
  by_contra! hz
  obtain ⟨c,hc,C,b⟩ := band.euler
  have cp := zero_lt_one.trans hc
  have clog := log_pos hc
  have u (x : ℝ) (hx : 1 < x) :
      Real.exp (total E.logWt x).re * (1-c^(1-x)) ≤ C := by
    have d : HasSum (term E.logWt x) (total E.logWt x) :=
      Abs.hasSum (s := x) (E.log_abs hx)
    refine le_of_tendsto' (((Complex.continuous_re.tendsto _).comp d).rexp.mul_const _)
      (fun Q => ?_)
    let V := Q.filter (fun q => E q ≠ 0)
    rw [Function.comp_apply, ← sum_subset (s₁ := V) (filter_subset ..),
      Complex.re_sum, Real.exp_sum]
    · refine le_trans ?_ (b x hx (V.image Prod.fst) ?_)
      · refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr
          (rpow_le_one_of_one_le_of_nonpos hc.le (by linarith)))
        rw [prod_image]
        · refine prod_le_prod₀ (fun _ _ => (exp_pos _).le) ?_
          rintro ⟨p,k⟩ hq
          obtain rfl : k = 1 := (sup _ (mem_filter.mp hq).2).2

          have pp : (0:ℝ) < p := by exact_mod_cast p.prop.pos
          have e : Complex.exp (-(x:ℂ) * ((PP.y (p,1)):ℂ)) = ((p:ℝ)^(-x):ℝ) := by
            rw [rpow_def_of_pos pp, mul_comm (log _), ← ppn_log]
            simp [ppn,PP.p,PP.k]
          rw [term,e]
          simpa [Echo.logWt,PP.k] using step p x hx
        · exact fun q hq r hr e => Prod.ext e ((sup _ (mem_filter.mp hq).2).2.trans
            (sup _ (mem_filter.mp hr).2).2.symm)
      · exact fun _ hp => by
          obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
          exact (sup _ (mem_filter.mp hq).2).1
    · intro q hq nq
      have : E q = 0 := not_not.mp (fun n => nq (mem_filter.mpr ⟨hq,n⟩))
      simp [term,Echo.logWt,this]
  have d : HasDerivAt (fun x : ℝ => 1 - c^(1-x)) (log c) 1 := by
    simp_rw [rpow_def_of_pos cp]
    simpa using ((((hasDerivAt_id' (1:ℝ)).const_sub 1).const_mul (log c)).exp).const_sub 1
  have v := (growth h hz).atTop_mul_pos clog
    (d.tendsto_slope.mono_left (nhdsGT_le_nhdsNE _))

  obtain ⟨x,hx,e⟩ := ((eventually_mem_nhdsWithin.and (v.eventually (eventually_gt_atTop C)))).exists
  change 1 < x at hx
  rw [slope_def_field] at e
  simp only [sub_self, rpow_zero, sub_zero] at e
  rw [mul_assoc,mul_div_cancel₀ _ (sub_ne_zero.mpr hx.ne')] at e
  exact (u x hx).not_gt e

theorem Band.score (band : Band t S) (good : S ∈ cofinite) {f : Primes → ℂ} {z : ℂ}
    (score : Score f z) (le : ∀ᶠ p in cofinite, (f p).re ≤ ‖t p‖ ^ 2) :
    z.re ≤ 1 := by
  classical
  by_contra! h
  obtain ⟨d,dz,d1⟩ := exists_between ((div_lt_one (zero_lt_one.trans h)).mpr h)
  have d0 : 0 < d := lt_trans (one_div_pos.mpr (by linarith)) dz
  rw [div_lt_iff₀ (by linarith)] at dz
  obtain ⟨E,w,e⟩ := score
  obtain ⟨C,C0,b⟩ := E.bound
  let R (q : PP) : Prop := q.2 = 1 ∧ q.1 ∈ S ∧
    (E q).re ≤ ‖t q.1‖^2 ∧ C / (q.1 : ℝ) ≤ 1-d
  let D : Echo := ⟨fun q => if R q then E q else 0,
    ⟨C,C0,fun q => by dsimp; split; exact b _; simpa⟩⟩
  have de (q) : D q = if R q then E q else 0 := rfl
  have dw : D.Load z := by
    have top : Tendsto (fun q : Primes => (q : ℝ)) cofinite atTop :=
      tendsto_natCast_atTop_atTop.comp
        (show Tendsto (fun q : Primes => q.val) cofinite atTop by
          rw [← Nat.cofinite_eq_atTop]; exact Subtype.val_injective.tendsto_cofinite)
    have wd : (D-E).Load 0 := Echo.load_small (by
      filter_upwards [good,e,le, (top.const_div_atTop C).eventually
        (ge_mem_nhds (sub_pos.mpr d1))] with p g i l c
      rw [Echo.sub_apply,de,ite_eq_left (show R _ from ⟨rfl,g,i ▸ l,c⟩), sub_self])

    simpa using wd.add w
  refine not_le.mpr (show 1 < ((d : ℂ)*z).re by simpa) (band.product (dw.mul d) ?_ ?_)
  · intro q nq
    rw [Echo.smul_apply,de] at nq
    split at nq
    · next h => exact ⟨h.2.1,h.1⟩
    · simp at nq
  · intro p x hx
    rw [Echo.smul_apply,de]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      mul_assoc]
    have p1 : (1:ℝ) ≤ p := by exact_mod_cast p.prop.one_lt.le
    have pp := zero_lt_one.trans_le p1
    have px : 0 < (p:ℝ)^(-x) := by positivity
    split_ifs with hp
    · set v := (E (p,1)).re * (p:ℝ)^(-x)
      by_cases vp : 0 ≤ v
      · have vb : v ≤ 1-d := calc
          v ≤ C * (p:ℝ)^(-(1:ℝ)) := mul_le_mul
            ((Complex.re_le_norm _).trans (b _))
            (rpow_le_rpow_of_exponent_le p1 (neg_le_neg hx.le)) px.le C0
          _ ≤ _ := by simpa [div_eq_mul_inv, rpow_neg pp.le] using hp.2.2.2
        have small : d * v ≤ 1-d := by nlinarith
        refine (Real.exp_bound_div_one_sub_of_interval (by positivity) (by linarith)).trans ?_
        refine le_trans ?_ (add_le_add le_rfl
          (mul_le_mul_of_nonneg_right hp.2.2.1 px.le))
        change _ ≤ 1 + v
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      · exact (exp_le_one_iff.mpr (by nlinarith)).trans (le_add_of_nonneg_right (by positivity))
    · simp; positivity
