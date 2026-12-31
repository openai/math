module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Seats
import OAI.NumberTheory.Langlands.Tensor.GaussianBounds

/-!
# From two-by-two switch to detector inequality
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar

open Thread Bose Tensor Filter Real
open scoped Classical

/-- Sharp asymptotic width of sites within a thin longitudinal tube,
including both axis endpoints. -/
private lemma thin :
  ∀ {t D δ : ℝ}, 0 < t → 0 < D → 0 < δ →
    ∀ᶠ i in omega.f, ∀ s : Finset Space, 0 ∈ s → pt (i.s * D) 0 ∈ s →
      (∀ z ∈ s, Rail i 0 D z) →
      dist (t/i.s * meanWidth s) (t*D) ≤ δ := by
  intro t D δ ht hD hδ
  have err : Tendsto (fun i : Index => t * ballWidth Space / √i.s) omega.f (nhds 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_s)
  filter_upwards [err.eventually (ge_mem_nhds hδ)] with i he
  intro s h0 h1 tube
  have hp := i.s_pos
  have norm : ‖pt (i.s*D) 0‖ = i.s*D := by
    rw [WithLp.prod_norm_eq_of_L2]
    simp [pt, abs_of_pos hp, abs_of_pos hD, sqrt_sq (mul_pos hp hD).le]
  have low : i.s*D ≤ meanWidth s := by
    rw [← norm, ← meanWidth_zero_pair]
    exact meanWidth_mono (Finset.insert_subset h0 (Finset.singleton_subset_iff.mpr h1))
  have upp : meanWidth s ≤ i.s*D + √i.s * ballWidth Space := by
    rw [← norm]
    apply meanWidth_tube ⟨_, h0⟩
    intro y hy
    obtain ⟨x, ⟨xl,xr⟩, e⟩ := tube y hy
    have ax : (x/D) • pt (i.s*D) 0 = pt (i.s*x) 0 := by
      change pt ((x/D)*(i.s*D)) ((x/D) • (0 : ℂ)) = _
      rw [smul_zero]
      congr 1
      field_simp
    refine ⟨x/D, by positivity, (div_le_one hD).mpr xr, by rwa [ax]⟩
  have bound : 0 ≤ t/i.s := by positivity
  replace low := mul_le_mul_of_nonneg_left low bound
  replace upp := mul_le_mul_of_nonneg_left upp bound
  rw [mul_add, show t/i.s * (√i.s * ballWidth Space) = t * ballWidth Space / √i.s by
    field_simp; rw [sq_sqrt hp.le]] at upp
  rw [show t/i.s * (i.s*D) = t*D by field_simp] at low upp
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr low)]
  exact sub_le_iff_le_add'.mpr (upp.trans (add_le_add le_rfl he))

lemma Rail.mono {i : Index} {a b c d} {z} (h : Rail i a b z) (hc : c ≤ a) (hd : b ≤ d) :
    Rail i c d z := by
  obtain ⟨x, ⟨xl, xr⟩, h⟩ := h
  exact ⟨x, ⟨hc.trans xl, xr.trans hd⟩, h⟩

private def post (i : Index) (D : ℝ) := pt (i.s * D) 0

private def row (i : Index) (D : ℝ) := i.sites.image (post i D + ·)

private lemma rail_row {i : Index} {D} {z : Space} (hz : z ∈ row i D) :
    Rail i D D z := by
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
  exact ⟨D, ⟨le_rfl, le_rfl⟩, by
    rw [post, add_sub_cancel_left]
    exact i.sites_bound _ hw⟩

private lemma post_mem (i : Index) (D) : post i D ∈ row i D :=
  Finset.mem_image.mpr ⟨0, i.zero_mem, add_zero _⟩

private def pullBack (i : Index) (d : ℝ) (s : Finset Space) :=
  s.image (pt (-(i.s * d)) 0 + ·)

private lemma pullBack_zero (i : Index) (s : Finset Space) : pullBack i 0 s = s := by
  simp [pullBack, show pt 0 0 = 0 from rfl]

private lemma pull_eq (i : Index) (d x : ℝ) :
    pt (-(i.s * d)) 0 + pt (i.s * x) 0 = pt (i.s * (x-d)) 0 := by
  change pt (-(i.s*d) + i.s*x) (0+0) = _
  rw [zero_add, add_comm, mul_sub]
  rfl

private lemma bridge {t D d δ : ℝ} (ht : 0 < t) (hD : d < D) (hδ : 0 < δ) :
    ∀ᶠ i in omega.f, ∀ s : Finset Space, post i D ∈ s →
      (∀ z ∈ s, Rail i d D z) →
      dist (t/i.s * meanWidth (i.sites ∪ pullBack i d s)) (t*(D-d)) ≤ δ := by
  filter_upwards [thin ht (sub_pos.mpr hD) hδ] with i hi
  intro s hs h
  apply hi _ (Finset.mem_union_left _ i.zero_mem)
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hs, pull_eq ..⟩)
  intro z hz
  rcases Finset.mem_union.mp hz with hl|hr
  · exact ⟨0, ⟨le_rfl, sub_nonneg.mpr hD.le⟩, by
      rw [mul_zero, show pt 0 0 = 0 from rfl, sub_zero]
      exact i.sites_bound _ hl⟩

  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨x, ⟨xl,xr⟩, h⟩ := h _ hw
    exact ⟨x-d, ⟨sub_nonneg.mpr xl, by gcongr⟩, by
      rw [← pull_eq, add_sub_add_left_eq_sub]
      exact h⟩

private lemma halls {t D d k δ : ℝ} (ht : 0 < t) (hd : 0 < d)
    (hk : d < k) (hD : k < D) (hδ : 0 < δ) :
    ∀ᶠ i in omega.f, ∀ s : Finset Space, (∀ z ∈ s, Rail i d D z) →
      ∃ H : Hall, H.Fits ∧ H.L = i.sites ∧ H.B = row i k ∧ H.d = i.s*d ∧ s ⊆ H.R ∧
        dist (t/i.s * H.far) (t*D) ≤ δ ∧
        dist (t/i.s * H.near) (t*(D-d)) ≤ δ ∧
        dist (t/i.s * H.cheap) (t*(k-d)) ≤ δ := by
  obtain ⟨r, hr, rδ, rk, rD, rd⟩ : ∃ r : ℝ, 0 < r ∧ r < δ ∧ r < t*(k-d) ∧
      r < t*(D-k)/2 ∧ r < t*d/2 := by
    simp only [← lt_min_iff]
    have := sub_pos.mpr hD
    have := sub_pos.mpr hk
    exact exists_between (by positivity)

  have g := hk.trans hD
  filter_upwards [bridge ht (hd.trans g) hr, bridge ht g hr,
    bridge ht hk hr] with i f n c
  intro s hs
  let H : Hall := {
    L := i.sites, B := row i k, d := i.s*d, R := row i k ∪ (row i D ∪ s)
    neL := ⟨_, i.zero_mem⟩
    neR := ⟨_, Finset.mem_union_left _ (post_mem ..)⟩
    sub := Finset.subset_union_left, nonneg := mul_nonneg i.s_pos.le hd.le }
  have endpt : post i D ∈ H.R :=
    Finset.mem_union_right _ (Finset.mem_union_left _ (post_mem ..))
  have hR (z) (hz : z ∈ H.R) : Rail i d D z := by
    rcases Finset.mem_union.mp hz with h|h
    · exact (rail_row h).mono hk.le hD.le
    rcases Finset.mem_union.mp h with h|h
    · exact (rail_row h).mono g.le le_rfl
    exact hs z h
  have bc : dist (t/i.s * H.cheap) (t*(k-d)) ≤ r :=
    c _ (post_mem ..) (fun _ h => (rail_row h).mono hk.le le_rfl)
  have bn : dist (t/i.s * H.near) (t*(D-d)) ≤ r := n _ endpt hR
  have bf : dist (t/i.s * H.far) (t*D) ≤ r := by
    have w := f _ endpt (fun z h => (hR z h).mono hd.le le_rfl)
    rw [pullBack_zero, sub_zero] at w
    exact w
  refine ⟨H, ?_, rfl, rfl, rfl, Finset.subset_union_right.trans Finset.subset_union_right,
    bf.trans rδ.le, bn.trans rδ.le, bc.trans rδ.le⟩

  simp only [Real.dist_eq, abs_le] at bf bn bc
  have hi := div_pos ht i.s_pos
  refine ⟨(mul_lt_mul_iff_right₀ hi).mp ?_, (mul_le_mul_iff_right₀ hi).mp ?_,
    (mul_le_mul_iff_right₀ hi).mp ?_⟩ <;>
    linarith only [bf, bn, bc, rk, rD, rd]

private lemma lower {s a : ℝ} (hs : 0 < s) {x : EReal} (h : ↑a ≤ (s:EReal) * x) :
    ↑(s⁻¹*a) ≤ x := by
  rw [EReal.coe_mul]
  have g := mul_le_mul_of_nonneg_left h
    (show 0 ≤ (↑(s⁻¹):EReal) from by positivity)
  rwa [← mul_assoc, ← EReal.coe_mul _ s, inv_mul_cancel₀ hs.ne', EReal.coe_one, one_mul] at g

private lemma upper {s a : ℝ} (hs : 0 < s) {x : EReal} (h : (s:EReal) * x ≤ a) :
    x ≤ ↑(s⁻¹*a) := by
  have g := mul_le_mul_of_nonneg_left h
    (show 0 ≤ (↑(s⁻¹):EReal) from by positivity)
  rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hs.ne', EReal.coe_one, one_mul] at g
  rw [EReal.coe_mul]
  exact g

variable [SeatsAPI]

private lemma scaled {H : Hall} {K I : Type} [Field K] [Fintype I] [Nonempty I]
    {p : Price Space K} {τ} (hp : p.MetricLaw τ) (hs : τ.side = 0) (fits : H.Fits)
    {i : Index} {t U : ℝ} (ht : 0 < t) (hd : H.d = i.s*(U*t))
    {δ a b c x : ℝ} (hδ : 0 ≤ δ)
    {l l' r r' : Sheet Space (I → K)}
    (hl : l.support ⊆ H.L) (hl' : l'.support ⊆ H.L)
    (hr : r.support ⊆ H.B) (hr' : r'.support ⊆ H.R)
    (hf : ↑(-δ) ≤ earn i p t 0 l r) (ha : earn i p t 0 l r' ≤ a)
    (hx : ↑x ≤ earn i p t 0 l' r')
    (hn : earn i p t U l r ≤ δ) (hb : earn i p t U l' r ≤ b)
    (hc : earn i p t U l r' ≤ c) (hc' : earn i p t U l' r' ≤ c) :
    Switch (t/i.s * H.far) (t/i.s * H.near) (t/i.s * H.cheap) δ a b c x := by
  simp only [earn, zero_mul, mul_zero] at hf ha hx
  simp only [earn, ← hd] at hn hb hc hc'
  have hi := div_pos ht i.s_pos
  have lf := lower hi hf
  rw [mul_neg] at lf
  have w := SeatsAPI.switch hp hs fits (mul_nonneg (inv_pos.mpr hi).le hδ)
    (.mk hl hl' hr hr' lf (upper hi ha) (lower hi hx)
      (upper hi hn) (upper hi hb) (upper hi hc) (upper hi hc'))
  simpa only [mul_inv_cancel_left₀ hi.ne'] using w.scale hi.ne'

theorem kick [SheetAPI] : KickAPI where
  kick := by
    intro K _ T A x y hx hy l U S t a c top ε hl hU hS ht hac htop hε lo
    have pU := mul_pos hU ht
    have pl := mul_pos hl ht
    have p := mul_pos (add_pos hU hl) ht
    have d₁ : U*t < (U+l)*t := by gcongr; linarith
    have d₂ : (U+l)*t < S*t := by gcongr
    have hn : 0 < t * (S*t-U*t) := mul_pos ht (sub_pos.mpr (d₁.trans d₂))
    have hw : t * (S*t-U*t) < t * (S*t) := by gcongr; linarith
    have hp := mul_pos ht (sub_pos.mpr d₁)
    obtain ⟨δ,hδ,bad⟩ := Switch.robust hn hp hw hac htop lo hε
    filter_upwards [halls ht pU d₁ d₂ hδ,
      hx.supported, hy.supported,
      hy.partner _ p _ (div_pos hδ ht), hy.partner _ pl _ (div_pos hδ ht)]
      with i arrange xs ys f n
    intro w r hpost b hlo hb hprice ca cn cn'
    obtain ⟨H,fits,hL,hB,hd,hR,v,v',v''⟩ := arrange _ hpost
    let inactive := last (i.s * ((U+l)*t)) (y.up i (T.tag i w))
    have hr : inactive.support ⊆ H.B := by
      unfold inactive last
      rw [hB, Sheet.support_shift, Sheet.support_place]
      exact Finset.image_subset_image (ys _).2
    by_contra! big
    apply bad _ _ _ b v v' v'' hlo (hb.trans (le_add_of_nonneg_right hδ.le))

    specialize xs (T.tag i w)
    specialize ys (T.tag i w)
    rw [← hL] at xs ys
    have hi : 0 ≤ (t:EReal) := by positivity
    have jump : U+l-U = l := by ring
    have td : t*(δ/t) = δ := by field_simp
    refine scaled (T.law i w) (T.side i w) fits ht hd hδ.le ys.1 xs.1 hr hR ?_
      (ca.trans (EReal.coe_le_coe_iff.mpr (by linarith))) ?_ ?_ ?_
      (cn.trans (EReal.coe_le_coe_iff.mpr (by linarith)))
      (cn'.trans (EReal.coe_le_coe_iff.mpr (by linarith)))
    · change _ ≤ income _ _ y i w (last _ _)
      rw [income_last, sub_zero]
      have g := mul_le_mul_of_nonneg_left (f w).1 hi
      rwa [← EReal.coe_mul, mul_neg, td] at g
    · have e :
          t*((U+l)*t-U*t)*((c-a+(top-b))/(t*(S*t)-t*(S*t-U*t))) =
            l/U * (c-a+(top-b)) := by
        rw [show t*(S*t)-t*(S*t-U*t) = t^2 * U by ring]
        field_simp
        ring
      rw [e]
      exact big.le
    · change income _ _ y i w (last _ _) ≤ _
      rw [income_last, jump]
      have g := mul_le_mul_of_nonneg_left (n w).2 hi
      rwa [← EReal.coe_mul, td] at g
    · change income _ _ x i w (last _ _) ≤ _
      rwa [income_last, jump]

end OAI.NumberTheory.Langlands.WeightMonodromy.Solar
