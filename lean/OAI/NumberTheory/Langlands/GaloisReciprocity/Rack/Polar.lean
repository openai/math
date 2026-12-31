module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Rack.PolarBase
public import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.Sequences
import OAI.NumberTheory.Langlands.RankedLimit

/-!
# Polarization lemma

To obtain a convex function of rank as a lower bound for an objective,
minimize the difference. Take a minimizing sequence also maximizing
rank in the limit. It is Cauchy even when compared on *separate*
copies: taking the join and the meet cannot increase the total,
so the join is minimizing as well.

Rigidity now yields a bare point limit, which suffices to check the
lower bound.
-/

noncomputable section

open Set Filter Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Rack

variable {X : Rack}

private theorem bare_tri {A B : Alphabet} (x : X.Cut A) (y : X.Cut B)
    (a b : X.Cut finiteKit.unit) :
    rdist a b ≤ rdist x (X.push (.bare _) a) +
      (X.apartDist x y + rdist y (X.push (.bare _) b)) := by
  rw [← X.rdist_push (.bare (A.prod B))]
  refine (rdist_triangle _ (X.push (.left A B) x) _).trans
    (add_le_add ?_ ((rdist_triangle _ (X.push (.right A B) y) _).trans (add_le_add le_rfl ?_)))
  · rw [rdist_comm, ← Port.bare_trans (.left A B), X.push_trans, X.rdist_push]
  · rw [← Port.bare_trans (.right A B), X.push_trans, X.rdist_push]

private theorem collapse (hr : X.Rigid) {A : ℕ → Alphabet} (x : ∀ n, X.Cut (A n))
    (hd : Tendsto (fun p : ℕ × ℕ => X.apartDist (x p.1) (x p.2)) (atTop ×ˢ atTop) (𝓝 0)) :
    ∃ a, Tendsto (fun n => rdist (x n) (X.push (.bare _) a)) atTop (𝓝 0) := by
  choose y hy using fun n => hr (x n)
  have ht : Tendsto (fun n => rdist (x n) (X.push (.bare _) (y n))) atTop (𝓝 0) :=
    squeeze_zero (fun _ => rdist_nonneg ..) hy (hd.comp (tendsto_id.prodMk tendsto_id))
  let := Ranked.metricSpace (X.Cut finiteKit.unit)
  have := RankMetric.completeSpace (X.Cut finiteKit.unit)
  have hc : CauchySeq y := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0, ← prod_atTop_atTop_eq]
    apply squeeze_zero (fun _ => dist_nonneg) (fun p => bare_tri (x p.1) (x p.2) _ _)
    simpa using (ht.comp tendsto_fst).add (hd.add (ht.comp tendsto_snd))
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨a, squeeze_zero (fun _ => rdist_nonneg ..)
    (fun n => rdist_triangle _ (X.push (.bare _) (y n)) _) ?_⟩
  simp_rw [rdist_push]
  simpa only [add_zero] using! ht.add (tendsto_iff_dist_tendsto_zero.mp ha)

private theorem choose_seq {I : Type*} [Nonempty I] (g : I → EReal)
    (k : I → ℝ) (hk : ∀ i, k i ∈ Icc 0 1) :
    ∃ (w : EReal) (a : ℝ) (x : ℕ → I),
      (∀ i, w ≤ g i) ∧ Tendsto (g ∘ x) atTop (𝓝 w) ∧ Tendsto (k ∘ x) atTop (𝓝 a) ∧
      ∀ b > a, ∀ᶠ t in 𝓝 w, ∀ i, g i = t → k i < b := by
  let p (i : I) := (g i, k i)
  let s := closure (range p)
  have hs : IsCompact s :=
    (isCompact_univ.prod isCompact_Icc).closure_of_subset
      (range_subset_iff.mpr fun i => ⟨mem_univ _, hk i⟩)
  obtain ⟨q,hq,hm⟩ := hs.exists_isMinOn (range_nonempty p).closure continuous_fst.continuousOn
  obtain ⟨⟨w,a⟩, ⟨hs',hw⟩, ha⟩ :=
    (hs.inter_right (isClosed_eq continuous_fst (continuous_const (y := q.1)))).exists_isMaxOn
      ⟨q, hq, rfl⟩ continuous_snd.continuousOn
  change w = q.1 at hw
  obtain ⟨y,hy,ht⟩ := mem_closure_iff_seq_limit.mp hs'
  choose x hx using hy
  rw [show y = p ∘ x from (funext hx).symm] at ht
  refine ⟨w, a, x, fun i => hw.le.trans (hm (subset_closure (mem_range_self i))),
    (continuous_fst.tendsto _).comp ht, (continuous_snd.tendsto _).comp ht, ?_⟩
  intro b hb
  have hs'' := (hs.inter_right (isClosed_le (continuous_const (y := b)) continuous_snd)).image
    continuous_fst
  have hw' : w ∉ Prod.fst '' (s ∩ {x | b ≤ x.2}) := by
    rintro ⟨z, ⟨hz,hb'⟩, he⟩
    exact hb.not_ge (le_trans hb' (ha ⟨hz,he.trans hw⟩))
  filter_upwards [hs''.isClosed.isOpen_compl.mem_nhds hw'] with t ht' i hi
  exact lt_of_not_ge fun hb' => ht' ⟨p i, ⟨subset_closure (mem_range_self _),hb'⟩, hi⟩

variable (g : ∀ ⦃A⦄, X.Cut A → EReal)

private def Uncross : Prop :=
  ∀ ⦃A B⦄ (x : X.Cut A) (y : X.Cut B),
    g (X.push (.left A B) x ⊔ X.push (.right A B) y) +
    g (X.push (.left A B) x ⊓ X.push (.right A B) y) ≤ g x + g y

private theorem close (hg : Uncross g) (w a : ℝ) (hw : ∀ ⦃A⦄ (x : X.Cut A), ↑w ≤ g x)
    {A : ℕ → Alphabet} (x : ∀ n, X.Cut (A n))
    (hgx : Tendsto (fun n => g (x n)) atTop (𝓝 ↑w))
    (ha : Tendsto (fun n => rk (x n)) atTop (𝓝 a))
    (hm : ∀ b > a, ∀ᶠ t in 𝓝 (↑w : EReal), ∀ ⦃B⦄ (y : X.Cut B), g y = t → rk y < b) :
    Tendsto (fun p : ℕ × ℕ => X.apartDist (x p.1) (x p.2)) (atTop ×ˢ atTop) (𝓝 0) := by
  let l : Filter (ℕ × ℕ) := atTop ×ˢ atTop
  let y (p : ℕ × ℕ) := X.push (.left _ (A p.2)) (x p.1)
  let z (p : ℕ × ℕ) := X.push (.right (A p.1) _) (x p.2)
  have hy : Tendsto (fun p => rk (y p)) l (𝓝 a) := by
    simp only [y, rk_push]
    exact ha.comp tendsto_fst
  have hz : Tendsto (fun p => rk (z p)) l (𝓝 a) := by
    simp only [z, rk_push]
    exact ha.comp tendsto_snd
  have ht : Tendsto (fun p => g (y p ⊔ z p)) l (𝓝 ↑w) := by
    have t : Tendsto (fun p => g (x p.1) + g (x p.2)) l (𝓝 (↑w + ↑w)) :=
      (EReal.continuousAt_add (by simp) (by simp)).tendsto.comp
        ((hgx.comp tendsto_fst).prodMk_nhds (hgx.comp tendsto_snd))
    have t' : Tendsto (fun p => g (x p.1) + g (x p.2) - ↑w) l (𝓝 (↑w + ↑w - ↑w)) :=
      (EReal.continuousAt_add (by simp) (by simp)).tendsto.comp
        (t.prodMk_nhds (tendsto_const_nhds (x := -(w : EReal))))
    rw [EReal.add_sub_cancel_right] at t'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t'
      (fun p => hw _) (fun p => (EReal.le_sub_iff_add_le (by simp) (by simp)).mpr ?_)
    exact (add_le_add le_rfl (hw _)).trans (hg (x p.1) (x p.2))
  have hj : Tendsto (fun p => rk (y p ⊔ z p)) l (𝓝 a) := by
    refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
    · filter_upwards [hy.eventually (lt_mem_nhds hb)] with p hp
      exact lt_of_lt_of_le hp (rk_mono le_sup_left)
    · filter_upwards [ht.eventually (hm b hb)] with p hp
      exact hp _ rfl
  have eq (p : ℕ × ℕ) : X.apartDist (x p.1) (x p.2) =
      rk (y p ⊔ z p) + rk (y p ⊔ z p) - (rk (y p) + rk (z p)) := by
    change rdist (y p) (z p) = _
    rw [rdist_eq, ← rk_sup_add_rk_inf (y p) (z p)]
    ring
  simp_rw [eq]
  simpa only [sub_self] using (hj.add hj).sub (hy.add hz)

private theorem polar_nonneg (hr : X.Rigid) (hg : Uncross g)
    (hb : ∃ c : ℝ, ∀ ⦃A⦄ (x : X.Cut A), ↑c ≤ g x)
    (ha : X.Anchored g) (h : ∀ x : X.Cut finiteKit.unit, 0 ≤ g x)
    {A} (x : X.Cut A) : 0 ≤ g x := by
  have : Nonempty (Sigma X.Cut) := ⟨⟨A,x⟩⟩
  obtain ⟨w,a,y,hw,hg',ha',hm⟩ := choose_seq (fun i : Sigma X.Cut => g i.2)
    (fun i => rk i.2) (fun i => ⟨rk_nonneg _, X.rk_le_one _⟩)
  apply le_trans _ (hw ⟨A,x⟩)
  by_cases ht : w = ⊤
  · simp [ht]
  obtain ⟨c,hc⟩ := hb
  have hb : (c : EReal) ≤ w := ge_of_tendsto' hg' (fun i => hc (y i).2)
  obtain ⟨w,rfl⟩ : ∃ w' : ℝ, (↑w' : EReal) = w :=
    ⟨_, EReal.coe_toReal ht (lt_of_lt_of_le (by simp) hb).ne'⟩
  have hd := close g hg w a (fun A x => hw ⟨A,x⟩) (fun n => (y n).2)
    hg' ha' (fun b h => (hm b h).mono fun _ h A x => h ⟨A,x⟩)
  obtain ⟨z,hz⟩ := collapse hr (fun n => (y n).2) hd
  exact (h z).trans (ha z (fun n => (y n).2) hz hg')

variable {φ : ℝ → ℝ}

private theorem quadrangle (hv : ConvexOn ℝ (Icc 0 1) φ)
    {a b x y : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    (hl : a ≤ x) (hr : x ≤ b) (he : b + a = x + y) :
    φ x + φ y ≤ φ b + φ a := by
  have h : x ∈ segment ℝ a b := by
    rw [segment_eq_Icc (hl.trans hr)]
    exact ⟨hl,hr⟩
  obtain ⟨u,v,hu,hv',he',rfl⟩ := h
  have hy : y = u • b + v • a := by
    simp only [smul_eq_mul] at *
    linear_combination -he - (a+b)*he'
  rw [hy]
  apply (add_le_add (hv.2 ha hb hu hv' he') (hv.2 hb ha hu hv' he')).trans_eq
  simp only [smul_eq_mul]
  linear_combination (φ a + φ b)*he'

private def diff (φ : ℝ → ℝ) ⦃A⦄ (x : X.Cut A) := g x - ↑(φ (rk x))

private theorem diff_uncross (hg : Uncross g) (hv : ConvexOn ℝ (Icc 0 1) φ) :
    Uncross (diff g φ) := by
  intro A B x y
  let a := X.push (.left A B) x
  let b := X.push (.right A B) y
  have h : -(φ (rk (a ⊔ b))) + -(φ (rk (a ⊓ b))) ≤ -(φ (rk x)) + -(φ (rk y)) := by
    rw [← neg_add, ← neg_add, neg_le_neg_iff, ← X.rk_push (.left A B) x,
      ← X.rk_push (.right A B) y]
    exact quadrangle hv ⟨rk_nonneg _, X.rk_le_one _⟩ ⟨rk_nonneg _, X.rk_le_one _⟩
      (rk_mono inf_le_left) (rk_mono le_sup_left) (rk_sup_add_rk_inf a b)
  replace h := EReal.coe_le_coe_iff.mpr h
  simp only [EReal.coe_add, EReal.coe_neg] at h
  simp only [diff, sub_eq_add_neg]
  rw [add_add_add_comm, add_add_add_comm (g x)]
  exact add_le_add (hg x y) h

private theorem diff_anchor (hg : X.Anchored g) (hc : Continuous φ) :
    X.Anchored (diff g φ) := by
  intro x A y c hd ht
  have hk : Tendsto (fun n => rk (y n)) atTop (𝓝 (rk x)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hd
    rw [Real.dist_eq, ← X.rk_push (.bare (A n)) x]
    exact abs_rk_sub_le_rdist _ _
  have ht' : Tendsto (fun n => diff g φ (y n) + ↑(φ (rk (y n)))) atTop
      (𝓝 (c + ↑(φ (rk x)))) :=
    (EReal.continuousAt_add (by simp) (by simp)).tendsto.comp
      (ht.prodMk_nhds (EReal.tendsto_coe.mpr ((hc.tendsto _).comp hk)))
  simp only [diff, EReal.sub_add_cancel] at ht'
  exact (EReal.sub_le_iff_le_add (by simp) (by simp)).mpr (hg x y hd ht')

private theorem diff_iff {A} (x : X.Cut A) :
    0 ≤ diff g φ x ↔ ↑(φ (rk x)) ≤ g x := by
  rw [diff, EReal.le_sub_iff_add_le (by simp) (by simp), zero_add]

/-- Polarization lemma: convex rank lower bounds extend from the singleton alphabet. -/
public theorem Rigid.polar (hr : X.Rigid)
    (hn : ∀ ⦃A⦄ (x : X.Cut A), 0 ≤ g x)
    (hg : ∀ ⦃A B⦄ (x : X.Cut A) (y : X.Cut B),
      g (X.push (.left A B) x ⊔ X.push (.right A B) y) +
      g (X.push (.left A B) x ⊓ X.push (.right A B) y) ≤ g x + g y)
    (ha : X.Anchored g) (hv : ConvexOn ℝ (Icc 0 1) φ) (hc : Continuous φ)
    (h : ∀ x : X.Cut finiteKit.unit, ↑(φ (rk x)) ≤ g x)
    {A} (x : X.Cut A) : ↑(φ (rk x)) ≤ g x := by
  refine (diff_iff g _).mp (polar_nonneg _ hr (diff_uncross g hg hv) ?_ (diff_anchor g ha hc)
    (fun y => (diff_iff g y).mpr (h y)) x)
  obtain ⟨c,hc'⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.image hc).bddAbove
  refine ⟨-c, fun A y => ?_⟩
  have hy : -c + φ (rk y) ≤ 0 := by
    rw [add_comm, ← sub_eq_add_neg, sub_nonpos]
    exact hc' ⟨_, ⟨rk_nonneg _, X.rk_le_one _⟩, rfl⟩
  rw [diff, EReal.le_sub_iff_add_le (by simp) (by simp), ← EReal.coe_add]
  exact (EReal.coe_nonpos.mpr hy).trans (hn y)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Rack
