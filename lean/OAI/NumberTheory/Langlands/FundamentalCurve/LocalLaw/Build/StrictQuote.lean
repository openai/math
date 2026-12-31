module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.NoSlack
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Test

/-!
# Contact comparison

Shortening against a small symmetric label colliding with the identity
forces strictness of the quote's lower bound at heights below the contact
integral of a positive-side label (`fc:localu:eq11`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

open MeasureTheory Filter Set Topology

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
variable {F : Family D} {w : Vec Two} {p q : Label D Two}

theorem shape_axis {r H} (s : (F.box w).Size p r H) (h : 0 < r) :
    (F.box w).ker p ≤ (F.box w).axis p.i (H + w p.j/r) := by
  refine s.shape.trans (cut_le _ (upper_shape p h _) (Box.upper_axis ..) ?_)
  filter_upwards [(F.box w).ae_mem] with x hx
  intro g
  change -x p.i + -x p.j/r ≤ _ at g
  have k : 0 ≤ -x p.j/r := div_nonneg (neg_nonneg.mpr (hx.2 _)) h.le
  change -_ ≤ x p.i
  linarith

theorem shape_cost {r H} (s : (F.box w).Size p r H) (hd : p.i ≠ p.j) (h : r ∈ Ioo 0 1) :
    (F.box w).ker p ≤ (F.cost w 1).cut (H + w p.j/r) := by
  refine s.shape.trans (cut_le _ (upper_shape p h.1 _) (Vec.upper 1 _) ?_)
  filter_upwards [(F.box w).ae_mem] with x hx
  intro g
  change -x p.i + -x p.j/r ≤ _ at g
  rw [linear_two hd,Vec.one_apply,Vec.one_apply]
  have k : -x p.j ≤ -x p.j/r := le_div_self (neg_nonneg.mpr (hx.2 _)) h.1 h.2.le
  linarith


theorem image_mem_ker :
    ((F.box w).test p).img ((F.box w).ker q) ≤ (F.box w).ker q := by
  unfold Box.ker
  rw [← RMap.gc, ← RMap.mul_img, ((F.box w).commute q p).eq, RMap.mul_img]
  exact (RMap.img_le ..).trans ((RMap.gc ..).mpr le_rfl)

/-- If the q-kernel fits inside the p-kernel when through width d,
its image by p lives in the prefix through width w-d. -/
theorem shortened {j : Two} {d} (hd : 0 < d)
    (k : ∀ v : Vec Two, v j = d → (F.box v).ker q ≤ (F.box v).ker p)
    (hw : d ≤ w j) :
    ((F.box w).test p).img ((F.box w).ker q) ≤ (F.box w).axis j (w j-d) := by
  let E := F.erosion (w.agree j d hd) (w j-d) (w j) (sub_nonneg.mpr hw) le_rfl (by simp)
  have a := E.mono (k _ (w.set_eq ..))
  rw [E.ker,E.ker, Box.axis_width, inf_top_eq, inf_top_eq] at a
  exact (RMap.gc ..).mpr ((RMap.pre_mono _ bot_le).trans a)

theorem ker_initial {j : Two} {a} {u : Vec Two}
    (E : (F.box w).Erosion (F.box u) j 0 a) (p) :
    E.lift ((F.box u).ker p) = (F.box w).ker p ⊓ (F.box w).axis j a := by
  rw [E.ker,Box.axis_zero]; rfl


/-- The same shortening bounds image cost. -/
theorem shortened_cost {d r H} (hd : 0 < d)
    (k : ∀ v : Vec Two, v q.j = d → (F.box v).ker q ≤ (F.box v).ker p)
    (hw : d < w q.j) (hr : r ∈ Ioo 0 1) (hn : q.i ≠ q.j)
    (s : ∀ u, (F.box u).Size q r H) :
    ((F.box w).test p).img ((F.box w).ker q) ≤
      (F.cost w 1).cut (H + (w q.j-d)/r) := by
  let u := w.set q.j _ (sub_pos.mpr hw)
  let E := F.erosion (w.agree q.j _ (sub_pos.mpr hw)) 0 (w q.j-d)
    le_rfl (by linarith) (by simp)
  have a := le_inf image_mem_ker (shortened hd k hw.le)
  rw [← ker_initial E] at a
  let t := H + (w q.j-d)/r
  have g : (F.box u).ker q ≤ (F.cost u 1).cut (t - (1 : Vec Two) q.j * 0) := by
    simpa [t,u] using shape_cost (s u) hn hr
  apply (a.trans (E.mono g)).trans
  rw [F.lift_cut,Box.axis_zero,sup_bot_eq]
  exact inf_le_left

/-- The kernel does not depend on which orientation represents a slit. -/
theorem ker_rev :
    (F.box w).ker q.rev = (F.box w).ker q := by
  unfold Box.ker
  rw [← (F.box w).cube.cut_empty]
  exact (F.good.comparison _ w.pos _).rev q


private theorem cannot_fit {a r H} (ha : 0 < a) (hi : a ≤ w q.i) (hj : a < w q.j)
    (hn : q.i ≠ q.j) (hp : 0 < sizeMass q) (mass : sizeMass q.rev = sizeMass q)
    (s : (F.box w).Size q r H) (s' : ∀ u, (F.box u).Size q.rev r H)
    (fit : H + w q.j/r ≤ w q.i) (fit' : H + a/r ≤ w q.j) :
    ¬(F.box w).ker q ≤ (F.box w).axis q.i a := by
  intro g
  let u := w.set q.i a ha
  have ei : u q.i = a := w.set_eq ..
  have ej : u q.j = w q.j := w.agree _ _ ha _ hn.symm
  let E := F.erosion (w.agree q.i a ha) 0 a le_rfl hi (by simp)
  have k : rk ((F.box w).ker q) = a * sizeMass q := by
    have e : (F.box w).ker q = E.lift ((F.box u).ker q.rev) := by
      rw [ker_rev,ker_initial,inf_eq_left.mpr g]
    have d : H + u q.rev.j/r ≤ u q.rev.i := by
      change H + u q.i/r ≤ u q.j
      rwa [ei,ej]
    rw [e, E.rk_lift,Box.axis_zero,rk_bot,add_zero,rank_shape (by simpa using hn.symm) (s' u) d,
      mass, Label.rev_j, ei]
  rw [rank_shape hn s fit] at k
  exact (mul_lt_mul_of_pos_right hj hp).ne k.symm


structure Thin (F : Family D) (p : Label D Two) (d r δ : ℝ) where
  q : Label D Two
  i : q.i = p.i
  j : q.j = p.j
  pos : 0 < sizeMass q
  mass : sizeMass q.rev = sizeMass q
  shape (w : Vec Two) : (F.box w).Size q r δ
  rev (w : Vec Two) : (F.box w).Size q.rev r δ
  fit (w : Vec Two) (h : w q.j = d) : (F.box w).ker q ≤ (F.box w).ker p

private theorem obstruction {R H c d} (h : Fence F 1 p H)
    (s : ∀ w, (F.box w).Size p R H) (hR : 0 < R) (hc : 0 ≤ c) (hd : 0 < d)
    {a b} (ha : 0 < a) (hb : a < b) (db : d < b) (k : H + b/R ≤ a)
    {r δ} (hr : r ∈ Ioo 0 1) (short : δ + (b-d)/r + c ≤ a) (fit : δ + a/r ≤ b)
    (T : Thin F p d r δ) :
    c - sizeMass p < F.quote 1 [p] c := by
  by_contra! e
  have n : T.q.i ≠ T.q.j := by rw [T.i,T.j]; exact h.distinct
  let W := max a (δ + b/r)
  let w := (Vec.const b (hd.trans db)).set p.i W (ha.trans_le (le_max_left ..))
  have wi : w p.i = W := Vec.set_eq ..
  have wj : w p.j = b := Vec.agree _ _ _ (ha.trans_le (le_max_left ..)) _ h.distinct.symm
  have aw : a ≤ w p.i := wi.symm ▸ le_max_left _ _
  have qb : w T.q.j = b := by rw [T.j,wj]

  apply cannot_fit (w := w) ha (by rw [T.i]; exact aw) (by rwa [qb])
    n T.pos T.mass (T.shape w) T.rev
    (by rw [T.i,wi,qb]; exact le_max_right ..) (by rwa [qb])
  rw [T.i]
  have g := shortened_cost hd T.fit (w := w) (by rwa [qb]) hr n T.shape
  rw [qb] at g
  let t := δ + (b-d)/r
  have gg : (F.box w).ker T.q ≤
      ((F.box w).test p).pre (((F.box w).test p).img ((F.cost w 1).cut (t+c)) ⊔ ⊥) :=
    (RMap.gc ..).mp (g.trans ((h.sharp hc e (short.trans aw)).trans le_sup_left))
  rw [pre_sup] at gg
  refine gg.trans (sup_le (F.level_axis h.distinct w (by simpa)) ?_)
  exact (shape_axis (s w) hR).trans (Box.axis_mono _ _ (by rwa [wj]))


/-- Symmetric bump. -/
private theorem bump (U : Set D) (h : IsOpen U) (e : (1:D) ∈ U) {m} (hm : 0 < m) :
    ∃ f, NTest U f ∧ checkTest f = f ∧ (∀ x, f x ≤ m) ∧
      0 < ∫ x, f x ∂vol := by
  obtain ⟨a,ha,b,k⟩ := NTest.cutoff h isCompact_singleton (singleton_subset_iff.mpr e)
  let g x := m * a x
  have hg : NTest U g := ha.mul_left continuous_const (fun _ => hm.le)
  let f x := min (g x) (checkTest g x)
  have cp (x) : 0 ≤ checkTest g x := mul_nonneg (scale_pos _).le (hg.nonneg _)
  have hf : NTest U f := by
    have c : Continuous (checkTest g) :=
      (continuous_scale.comp continuous_inv).mul (hg.continuous.comp continuous_inv)
    refine ⟨hg.toTestOn.of_subset (hg.continuous.min c) (closure_mono ?_),
      fun x => le_min (hg.nonneg _) (cp x)⟩
    exact fun x hx hz => hx (by change min _ _ = _; rw [hz,min_eq_left (cp _)])
  refine ⟨f,hf, ?_, fun x => (min_le_left ..).trans ?_, ?_⟩
  · ext x
    simp only [f,checkTest]
    rw [mul_min_of_nonneg _ _ (scale_pos _).le, inv_inv,scale_inv,
      inv_mul_cancel_left₀ (scale_pos _).ne',min_comm]
  · simpa using mul_le_mul_of_nonneg_left (b x) hm.le
  · have p : 0 < f 1 := by simpa [f,checkTest,g,k] using hm

    exact integral_pos_of_integrable_nonneg_nonzero hf.continuous
      (hf.continuous.integrable_of_hasCompactSupport hf.hasCompactSupport) hf.nonneg p.ne'

theorem thin (F : Family D) (i j : Two) (h : i ≠ j)
    {f : D → ℝ} (hf : NTest univ f) (e : 1 ∉ tsupport f)
    {d r δ : ℝ} (hd : d ∈ Ioo 0 (∫ x, f x ∂lam)) (hr : r ∈ Ioo 0 1) (hp : 0 < δ) :
    Nonempty (Thin F (.edge i j h f hf) d r δ) := by
  obtain ⟨U,hU,ε,hε,sh⟩ := F.good.shorten f hf e d hd.1 hd.2
  have n : {x : D | r < scale x} ∈ 𝓝 (1:D) :=
    (isOpen_lt continuous_const continuous_scale).mem_nhds (by simpa using hr.2)
  obtain ⟨K,kN,ks,kc⟩ := LocallyCompactSpace.local_compact_nhds _ _ (inter_mem n hU)
  obtain ⟨C,hC,B⟩ := F.good.bound K kc r hr.1 (fun _ hx => (ks hx).1)
  obtain ⟨g,hg,sym,small,pos⟩ := bump (interior K) isOpen_interior
    (mem_interior_iff_mem_nhds.mpr kN) (lt_min hε (div_pos hp hC))
  have supp := hg.support.trans interior_subset
  let q := Label.edge i j h g (hg.mono (subset_univ _))
  have rev : q.rev.f = g := sym
  have size (q' : Label D Two) (n : q'.i ≠ q'.j) (e : q'.f = g) w :
      (F.box w).Size q' r δ := by

    have g := B _ w.pos q' n (by rwa [e]) (δ/C) (fun x => by rw [e]; exact (small x).trans (min_le_right ..))
    rwa [mul_div_cancel₀ _ hC.ne'] at g
  refine ⟨q,rfl,rfl,pos,?_,size _ h rfl,size _ h.symm rev, ?_⟩
  · unfold sizeMass
    rw [rev]; rfl
  · intro w hw
    have l := sh g (hg.mono (subset_univ _)) (fun _ x => (ks (supp x)).2)
      (fun x => (small x).trans (min_le_left ..)) _ w.pos i j h
    change w j = d at hw
    rw [show (F.raw.box _ w.pos).axis j d = ⊤ from Box.axis_top _ _ hw.le, inf_top_eq] at l
    exact l


theorem strictQuote (F : Family D) (i j : Two) (hd : i ≠ j)
    {f : D → ℝ} (hf : NTest univ f) (hs : tsupport f ⊆ {x | 0 < time x})
    {c} (hc : 0 ≤ c) (hc' : c < ∫ x, f x ∂lam) :
    c - (∫ x, f x ∂vol) < F.quote 1 [Label.edge i j hd f hf] c := by
  obtain ⟨R,hR,hr⟩ : ∃ R, 1 < R ∧ ∀ x ∈ tsupport f, R < scale x := by
    by_cases n : (tsupport f).Nonempty
    · obtain ⟨x,hx,k⟩ := hf.toTestOn.compact.exists_isMinOn n continuous_scale.continuousOn
      obtain ⟨r,h,g⟩ := exists_between (Real.one_lt_exp_iff.mpr (hs hx))
      exact ⟨r,h,fun _ hy => g.trans_le (k hy)⟩
    · exact ⟨2,by norm_num,fun x h => (n ⟨x,h⟩).elim⟩
  have R0 := zero_lt_one.trans hR
  let p := Label.edge i j hd f hf
  obtain ⟨C,hC,B⟩ := F.good.bound _ hf.toTestOn.compact R R0 hr
  obtain ⟨m,hm⟩ := hf.hasCompactSupport.exists_bound_of_continuous hf.continuous
  let H := C*m
  have s (w) : (F.box w).Size p R H :=
    B _ w.pos p hd (Subset.refl _) m (fun x => (le_abs_self _).trans (hm x))
  have h : Fence F 1 p H := by
    have nn : 0 ≤ H := mul_nonneg hC.le ((norm_nonneg _).trans (hm 1))
    have hz : 1/R ≤ (1 : Vec Two) p.j := by
      rw [Vec.one_apply,div_le_iff₀ R0]; simpa using hR.le
    simpa using fence_of_size (z := (1 : Vec Two)) (p := p) R0 nn hd hz s
  have e : 1 ∉ tsupport f := fun k => lt_irrefl 0 (by simpa using hs k)
  obtain ⟨d,cd,ds⟩ := exists_between hc'
  obtain ⟨b,bh⟩ := exists_gt (max d (H/(1-R⁻¹)))
  rw [max_lt_iff, div_lt_iff₀ (sub_pos.mpr (inv_lt_one_of_one_lt₀ hR))] at bh
  obtain ⟨a,ka,hb⟩ := exists_between (show max (H+b/R) (b-d+c) < b by
    rw [max_lt_iff, div_eq_mul_inv]; constructor <;> linarith [bh.1,bh.2])
  obtain ⟨k,al⟩ := max_lt_iff.mp ka
  obtain ⟨δ,dd,dt⟩ := exists_between (lt_min (sub_pos.mpr al) (sub_pos.mpr hb))
  obtain ⟨ds',df⟩ := lt_min_iff.mp dt
  have div (x : ℝ) : Tendsto (fun r => δ + x/r) (𝓝[<] (1:ℝ)) (𝓝 (δ + x)) := by
    simpa using (((tendsto_const_nhds (x := x)).div
      (show Tendsto (fun x => x) (𝓝[<] (1:ℝ)) (𝓝 1) from tendsto_id'.mpr nhdsWithin_le_nhds) one_ne_zero).const_add δ)
  obtain ⟨r,r0,r1,st,fit⟩ := (show ∀ᶠ r in 𝓝[<] (1:ℝ), 0 < r ∧ r < 1 ∧
      δ+(b-d)/r+c ≤ a ∧ δ+a/r ≤ b by
    apply Eventually.and (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one))
    apply Eventually.and self_mem_nhdsWithin
    exact (((div _).add_const c).eventually (ge_mem_nhds (by linarith only [ds']))).and
      ((div a).eventually (ge_mem_nhds (by linarith only [df])))).exists
  have dp := hc.trans_lt cd
  obtain ⟨T⟩ := thin F i j hd hf e ⟨dp,ds⟩ ⟨r0,r1⟩ dd
  exact obstruction h s R0 hc dp (by linarith only [al,hc,bh.1])
    hb bh.1 k.le ⟨r0,r1⟩ st fit T

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
