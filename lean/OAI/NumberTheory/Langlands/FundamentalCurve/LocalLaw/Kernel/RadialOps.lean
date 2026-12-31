module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Kernel.RadialAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.RowOps
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.StateOps

/-!
# Separation by active representations; calculus of phase changes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Kernel

open Set Filter Topology _root_.MeasureTheory

attribute [local irreducible] score

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {K : Kernel D G} {E : Experiments D}
open scoped Analysis.Langlands.Frobenius

/-- In our setup a tie is either disallowed, or the scale locally constant. -/
def Ties (D : Type) [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D] :=
  period D ≠ 0 → ∀ x : D, ∀ᶠ y in 𝓝 x, scale y = scale x

variable {p q : ℝ} {f : D → ℝ}

lemma split_right (ht : Ties D) (hp : 0 < p) (hq : 0 < q) (hf : NTest (allowed p q) f) :
    ∃ g h, Right p q g ∧ NTest (allowed p q) h ∧ Right q p (checkTest h) ∧
      ∀ a, g a + h a = f a := by
  let U := {a : D | p ≤ scale a * q}
  let V := {a : D | scale a * q ≤ p}
  have cs : Continuous (fun a : D => scale a * q) := continuous_scale.mul continuous_const
  have cu : IsClosed U := isClosed_le continuous_const cs
  have cv : IsClosed V := isClosed_le cs continuous_const
  have i : (allowed p q ∩ U) ⊆ interior U := by
    intro x hx
    refine mem_interior_iff_mem_nhds.mpr ?_
    rcases hx with ⟨h|h, hu⟩
    · filter_upwards [ht h x] with y hy
      change p ≤ _
      rwa [hy]
    · filter_upwards [cs.continuousAt.eventually (lt_mem_nhds
        ((show p ≤ _ from hu).lt_of_ne h))] with _ hv using hv.le
  obtain ⟨k, hk, le, one⟩ := NTest.cutoff isOpen_interior
    (hf.compact.inter_right cu) (fun x hx => i ⟨hf.support hx.1,hx.2⟩)
  let g x := k x * f x
  let h x := (1-k x)*f x
  have tg : NTest (allowed p q) g := hf.mul_left hk.continuous hk.nonneg
  have th : NTest (allowed p q) h := hf.mul_left (continuous_const.sub hk.continuous)
    (fun x => sub_nonneg.mpr (le x))
  have sg : tsupport g ⊆ U :=
    tsupport_mul_subset_left.trans (hk.support.trans interior_subset)
  have mv : tsupport (checkTest h) ⊆ Inv.inv ⁻¹' V := by
    refine closure_minimal (fun x hx => ?_) (cv.preimage continuous_inv)
    change scale x⁻¹ * q ≤ p
    change scale x⁻¹ * ((1-k x⁻¹)*f x⁻¹) ≠ 0 at hx
    obtain ⟨k',nz⟩ := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hx).2
    exact le_of_not_gt (fun e => k' (sub_eq_zero.mpr
      (one _ ⟨subset_tsupport _ nz,e.le⟩).symm))
  exact ⟨g,h, ⟨hp,hq,tg,fun _ h => sg h⟩, th, ⟨hq,hp,th.checkTest,
    fun x hx => by
      have v : scale x⁻¹ * q ≤ p := mv hx
      rwa [scale_inv, inv_mul_le_iff₀ (scale_pos _)] at v⟩,
    fun a => by unfold g h; ring⟩

/-- Two gauges appear the same. -/
def Gray (K : Kernel D G) (a b : G) :=
  ∀ X, K.Active X → X.ρ a = X.ρ b

lemma Good.score_rel (H : K.Good E) (hp : 0 < p) (hq : 0 < q)
    (f : D → ℝ) (x y) :
    K.score p q f (y⁻¹*x) 1 = K.score p q f x y := by
  rw [← H.act hp hq f y, mul_inv_cancel_left, mul_one]

private lemma Good.gray_right [RowPW G] (H : K.Good E) (h : Right p q f)
    {a b x y : G} (e : K.Gray (x⁻¹*a) (y⁻¹*b)) :
    K.score p q f a x = K.score p q f b y := by
  let k g := K.score p q f g 1
  have c : Continuous k :=
    H.cont h.fst h.snd h.test continuous_id continuous_const
  have eq : (fun g => k ((x⁻¹*a)*g)) = (fun g => k ((y⁻¹*b)*g)) := by
    apply RowPW.ext (c.comp (continuous_const.mul continuous_id))
      (c.comp (continuous_const.mul continuous_id))
    intro X
    simp only [Function.comp_def,Pi.mul_apply,id_eq]
    rw [row_left X c, row_left X c]
    by_cases z : row X k = 0
    · simp only [z,mul_zero]
    · rw [ρ_inv, ρ_inv, e X ⟨p,q,f,h,z⟩]
  have v := congrFun eq 1
  simp only [k,mul_one,H.score_rel h.fst h.snd] at v
  exact v

lemma Good.score_add (H : K.Good E) (hp : 0 < p) (hq : 0 < q)
    {f g : D → ℝ} (hf : NTest (allowed p q) f) (hg : NTest (allowed p q) g)
    (x y) :
    K.score p q (fun a => f a + g a) x y = K.score p q f x y + K.score p q g x y := by
  unfold score
  exact integral_add ((H.loc hp hq x y).loc.integrable hf.toTestOn)
    ((H.loc hp hq x y).loc.integrable hg.toTestOn)

theorem Good.separate [RowPW G] (H : K.Good E) (ht : Ties D) (a b : G)
    (e : ∀ X, K.Active X → X.ρ a = X.ρ b) : a = b := by
  refine inv_mul_eq_one.mp (H.faithful _ (fun x p q hp hq y => H.ext hp hq ?_))
  intro f hf
  obtain ⟨g,h,hg,hh,hc,eq⟩ := split_right ht hp hq hf
  have gs : K.Gray (y⁻¹*(a⁻¹*b*x)) (y⁻¹*x) := by
    intro X hX
    have z : X.ρ (a⁻¹*b) = 1 := by rw [map_mul,← e X hX,← map_mul]; simp
    rw [map_mul, map_mul, map_mul X.ρ y⁻¹ x, z, one_mul]
  rw [← funext eq,H.score_add hp hq hg.test hh,H.score_add hp hq hg.test hh,
    H.gray_right hg gs,H.check hp hq hh,H.check hp hq hh x]
  congr 1
  refine H.gray_right hc (fun X hX => ?_)
  simpa using (show X.ρ (y⁻¹*(a⁻¹*b*x))⁻¹ = X.ρ (y⁻¹*x)⁻¹ from by
    rw [ρ_inv,ρ_inv,gs X hX])

variable {c : ℝ → G}

omit [IsTopologicalGroup G] [CompactSpace G] in
lemma Phase.zero (hc : Phase c) : c 0 = 1 := by simpa using (hc.add 0 0).symm

omit [IsTopologicalGroup G] [CompactSpace G] in
lemma Phase.neg (hc : Phase c) (t) : c (-t) = (c t)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← hc.add,neg_add_cancel,hc.zero])

omit [Group D] [TopologicalSpace D] [Setup D] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] in
lemma score_twist (p q : ℝ) (f : D → ℝ) (x y : G) :
    (K.twist c).score p q f x y = K.score p q f (c (Real.log p)*x) (c (Real.log q)*y) := by
  simp [score,twist]

lemma Good.twist_alias (H : K.Good E) (x x') :
    (K.twist c).Alias x x' ↔ K.Alias x x' := by
  constructor
  · intro h p q hp hq y
    have e := h p q hp hq ((c (Real.log q))⁻¹ * (c (Real.log p)*y))
    simpa only [twist,mul_inv_cancel_left,H.gauge hp hq] using e
  · intro h p q hp hq y
    have e := h p q hp hq ((c (Real.log p))⁻¹ * (c (Real.log q)*y))
    rw [← H.gauge hp hq (c (Real.log p)),← H.gauge hp hq (c (Real.log p)) x',
      mul_inv_cancel_left] at e
    exact e

lemma Good.mul_alias (H : K.Good E) (g x x') :
    K.Alias (g*x) (g*x') ↔ K.Alias x x' := by
  constructor
  · intro h p q hp hq y
    simpa only [H.gauge hp hq] using h p q hp hq (g*y)
  · intro h p q hp hq y
    rw [← H.gauge hp hq g⁻¹, ← H.gauge hp hq g⁻¹ (g*x'), inv_mul_cancel_left,
      inv_mul_cancel_left]
    exact h p q hp hq _

lemma Good.twist_recovery (H : K.Good E) (hc : Phase c) {P : Set ℝ} (hr : K.Recovery P) :
    (K.twist c).Recovery P := by
  intro I z x y zp full e
  let d p := c (Real.log p)
  have f p (hp : p ∈ P) (g : G) (s : Finset I) :
      ∃ i ∉ s, z i = p ∧ d (z i) * x i = g := by
    obtain ⟨i,hi,zi,xi⟩ := full p hp ((d p)⁻¹*g) s
    exact ⟨i,hi,zi,by rw [zi,xi,mul_inv_cancel_left]⟩
  obtain ⟨a,ha⟩ := hr z (fun i => d (z i)*x i) (fun i => d (z i)*y i) zp f e
  refine ⟨a,fun i => ?_⟩
  rw [H.twist_alias,← H.mul_alias (c (Real.log (z i))), ← mul_assoc _ a, hc.central _ a,
    mul_assoc]
  exact ha i

lemma Good.twist_good (H : K.Good E) (hc : Phase c) : (K.twist c).Good E where
  ord := H.ord
  loc hp hq _ _ := H.loc hp hq _ _
  gauge hp hq a x y := by
    simp only [twist, ← mul_assoc, hc.central _ a]
    rw [mul_assoc, mul_assoc, H.gauge hp hq]
  scale hp hq h _ hf x y := by
    rw [score_twist,score_twist,H.scale hp hq h hf,
      Real.log_mul h.ne' hp.ne',Real.log_mul h.ne' hq.ne',
      hc.add,hc.add,mul_assoc,mul_assoc,H.act hp hq]
  continuous := by
    intro p q hp hq f hf x y
    simp only [score_twist]
    have con := hc.continuous
    exact (H.continuous hp hq hf (c (Real.log p)*x) (c (Real.log q)*y)).tendsto.comp
      (show ContinuousAt (fun v : (ℝ × ℝ) × G × G =>
        (v.1, c (Real.log v.1.1)*v.2.1,c (Real.log v.1.2)*v.2.2)) ((p,q),x,y) from by
        fun_prop (disch := first | exact hp.ne' | exact hq.ne'))
  calls := by
    intro I _ z hz κ _ p b
    rw [← H.calls z hz p b, ← haar_left (fun i => c (Real.log (z i))) (f :=
      fun x => max (b - ∑ i, K.read (p i) x) 0)]
    · simp only [read,score_twist,Pi.mul_apply]
    · exact (continuous_const.sub (continuous_finsetSum _ fun _ _ =>
        H.cread z hz _)).max continuous_const
  recovery := H.twist_recovery hc H.recovery
  faithful g h := H.faithful g (fun x => (H.twist_alias ..).mp (h x))

lemma Good.twist_coeff (H : K.Good E) (X : UDual G) (hc : Phase c)
    (hp : 0 < p) (hq : 0 < q) (hf : NTest (allowed p q) f) :
    (K.twist c).coeff X p q f =
      X.ρ (c (Real.log q - Real.log p)) * K.coeff X p q f := by
  let u := (c (Real.log q))⁻¹ * c (Real.log p)
  have v : c (Real.log q - Real.log p) = u⁻¹ := by
    rw [sub_eq_add_neg,hc.add,hc.central (Real.log q), hc.neg]
    simp [u]
  have e x : (K.twist c).score p q f x 1 = K.score p q f (u*x) 1 := by
    rw [score_twist, ← H.act hp hq f (c (Real.log q))⁻¹, inv_mul_cancel_left,mul_assoc]
  simp only [coeff,e,v]
  exact row_left X (H.cont hp hq hf continuous_id continuous_const) u

variable {r t : ℝ}

namespace Right

lemma up (h : Right p q f) (hr : q ≤ r) : Right p r f := by
  rcases hr.eq_or_lt with rfl|hr
  · exact h
  have e a ha := lt_of_le_of_lt (h.side a ha) (mul_lt_mul_of_pos_left hr (scale_pos a))
  exact ⟨h.fst, h.snd.trans hr, ⟨⟨h.test.continuous,h.test.compact,
    fun a ha => Or.inr (e a ha).ne⟩, h.test.nonneg⟩, fun a ha => (e a ha).le⟩

lemma exp (h : Right p q f) (ht : 0 ≤ t) : Right p (Real.exp t * q) f :=
  h.up (le_mul_of_one_le_left h.snd.le (Real.one_le_exp_iff.mpr ht))

lemma scale_both (h : Right p q f) (hr : 0 < r) : Right (r*p) (r*q) f :=
  ⟨mul_pos hr h.fst, mul_pos hr h.snd, by rw [allowed_scale hr.ne']; exact h.test,
    fun a ha => by rw [mul_left_comm _ r]; exact mul_le_mul_of_nonneg_left (h.side a ha) hr.le⟩

lemma avg (h : Right p q f) : avgTest p q f = p * ∫ x, f x ∂vol := by
  rw [avgTest, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  by_cases hz : f a = 0
  · simp [hz]
  · simp only [min_eq_left (h.side a (subset_tsupport _ hz))]

end Right

namespace Good

variable (H : K.Good E) (X : UDual G)

include H

lemma scale_coeff (hp : 0 < p) (hq : 0 < q) (hf : NTest (allowed p q) f) (hr : 0 < r) :
    K.coeff X (r*p) (r*q) f = r • K.coeff X p q f := by
  simp only [coeff, H.scale hp hq hr hf, row_smul]

lemma continuous_coeff_up (h : Right p q f) :
    ContinuousOn (fun t => K.coeff X p (Real.exp t*q) f) (Ici 0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_row X (f := fun t : Ici (0:ℝ) =>
    fun x => K.score p (Real.exp t*q) f x 1)
  refine continuous_iff_continuousAt.mpr fun a => ?_
  have r := h.exp a.1.property
  exact (H.continuous r.fst r.snd r.test a.2 1).tendsto.comp
    ((continuous_const.prodMk
      ((Real.continuous_exp.comp (continuous_subtype_val.comp continuous_fst)).mul
        continuous_const)).prodMk (continuous_snd.prodMk continuous_const)).continuousAt

variable [RowPW G]
lemma extract_gauge (hp : 0 < p) (hq : 0 < q) (hf : NTest (allowed p q) f)
    (M : X.Mat) (g : G) :
    extract X M (fun x y => K.score p q f x (g*y)) =
      tr X (K.coeff X p q f * M) • X.ρ g := by
  simp only [fun x y => (H.score_rel hp hq f x (g*y)).symm]
  exact extract_relative X M (H.cont hp hq hf continuous_id continuous_const) g

lemma extract_score (hp : 0 < p) (hq : 0 < q) (hf : NTest (allowed p q) f)
    (M : X.Mat) :
    extract X M (K.score p q f) = tr X (K.coeff X p q f * M) • 1 := by
  simpa only [one_mul, map_one] using H.extract_gauge X hp hq hf M 1

variable [T2Space G]

lemma extract_avg {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    (hp : 0 < p) (hq : 0 < q) (hf : NTest (allowed p q) f) (M : X.Mat)
    (m : Mean Z) {g : Z → G} (cg : Continuous g) :
    extract X M (fun x y => m.expect fun z => K.score p q f x (g z*y)) =
      tr X (K.coeff X p q f * M) • m.cen (fun z => X.ρ (g z)) := by
  rw [extract_expect]
  · simp only [H.extract_gauge X hp hq hf M, Mean.cen_smul]
  · exact H.cont hp hq hf continuous_snd.fst ((cg.comp continuous_fst).mul continuous_snd.snd)

end Good

variable [RowPW G]

lemma normalize {X : UDual G} {A : X.Mat} (h : A ≠ 0) :
    ∃ M, tr X (A*M) = 1 := by
  have : ∃ M, tr X (A*M) ≠ 0 := by
    by_contra! hn
    exact h (tr_ext X fun M => by rw [hn,zero_mul,map_zero])
  obtain ⟨M,hM⟩ := this
  exact ⟨(tr X (A*M))⁻¹ • M, by rw [mul_smul_comm,map_smul,smul_eq_mul,inv_mul_cancel₀ hM]⟩

lemma Active.normalized {X : UDual G} (h : K.Active X) :
    ∃ p q f, Right p q f ∧ ∃ M, tr X (K.coeff X p q f * M) = 1 :=
  let ⟨_,_,_,hf,e⟩ := h
  ⟨_,_,_,hf,normalize e⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Kernel
