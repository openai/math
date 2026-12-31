module

public import OAI.NumberTheory.Langlands.ScoreLaw
import OAI.NumberTheory.Langlands.PairInd

/-!
# Pairing scores that agree on their overlap
-/

set_option autoImplicit false
namespace OAI.NumberTheory.Langlands

open Set Filter MeasureTheory
variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  {f g : Score L}

namespace Grid.Realizes

variable {Ω : Type*} [Preorder Ω] [MeasurableSpace Ω]
  {G : Grid Ω L} {x y : Ω → ℝ}

private lemma ae_nn (rx : G.Realizes f x) (hx : 0 ≤ f) : ∀ᵐ p ∂G.law, 0 ≤ x p :=
  ((G.realizes_constant 0).le_iff rx).mp hx

private lemma ae_overlap (rx : G.Realizes f x) (ry : G.Realizes g y)
    (h : ∀ t, 0 < t → f.gt t ⊓ g.gt 0 ≤ g.gt t) :
    ∀ᵐ p ∂G.law, 0 < y p → x p ≤ y p := by
  have step : ∀ᵐ p ∂G.law, ∀ q : ℚ, (0:ℝ) < q → q < x p ∧ 0 < y p → q < y p := by
    rw [ae_all_iff]
    intro q
    rw [ae_all_iff]
    intro hq
    refine (G.cut_le_cut_iff ((rx.event_gt q).inter (ry.event_gt 0)) (ry.event_gt q)).mp ?_
    rw [G.cut_inter (rx.event_gt q) (ry.event_gt 0),rx.cut_gt,ry.cut_gt,ry.cut_gt]
    exact h _ hq
  filter_upwards [step] with p hp hy
  by_contra! ht
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn ht
  exact (hp q (hy.trans hq) ⟨hq',hy⟩).asymm hq

private lemma ae_disjoint (rx : G.Realizes f x) (ry : G.Realizes g y)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (h : f.gt 0 ⊓ g.gt 0 = ⊥) :
    ∀ᵐ p ∂G.law, x p = 0 ∨ y p = 0 := by
  have hs : ∀ᵐ p ∂G.law, 0 < x p ∧ 0 < y p → False := by
    refine (G.cut_le_cut_iff ((rx.event_gt 0).inter (ry.event_gt 0)) UpperEvent.empty).mp ?_
    rw [G.cut_inter (rx.event_gt 0) (ry.event_gt 0),rx.cut_gt,ry.cut_gt,h]
    exact bot_le
  filter_upwards [hs, rx.ae_nn hf,ry.ae_nn hg]; grind

end Grid.Realizes
namespace Score

public lemma pair_overlap (hf : 0 ≤ f) (hg : 0 ≤ g)
    (h : ∀ t, 0 < t → f.gt t ⊓ g.gt 0 ≤ g.gt t)
    (h' : ∀ t, 0 < t → g.gt t ⊓ f.gt 0 ≤ f.gt t) :
    f.pair g = (f ⊓ g).pair (f ⊓ g) := by
  have x := f.realizes_fst g
  have y := f.realizes_snd g
  rw [x.pair y,(x.inf y).pair (x.inf y)]
  refine integral_congr_ae ?_
  filter_upwards [x.ae_nn hf,y.ae_nn hg,x.ae_overlap y h,y.ae_overlap x h']
  grind

public lemma pair_of_apart (hf : 0 ≤ f) (hg : 0 ≤ g) (h : f.gt 0 ⊓ g.gt 0 = ⊥) :
    f.pair g = 0 := by
  have x := f.realizes_fst g
  have y := f.realizes_snd g
  rw [x.pair y]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [x.ae_disjoint y hf hg h]
  simp_all

public lemma sup_of_apart (hf : 0 ≤ f) (hg : 0 ≤ g) (h : f.gt 0 ⊓ g.gt 0 = ⊥) :
    f ⊔ g = f + g := by
  have x := f.realizes_fst g
  have y := f.realizes_snd g
  apply ((x.sup y).eq_iff (x.add y)).mpr
  filter_upwards [x.ae_nn hf,y.ae_nn hg,x.ae_disjoint y hf hg h]; grind

public lemma footprint_bound (hg : 0 ≤ g) (hf' : f.L2) (hg' : g.L2)
    {a} (h : g.gt 0 ≤ f.ge a) : g.mean * a ≤ f.pair g := by
  have x := f.realizes_fst g
  have y := f.realizes_snd g
  rw [x.pair y,y.mean,mul_comm, ← integral_const_mul]
  have hs : ∀ᵐ p ∂(f.pairGrid g).law, 0 < p.2 → a ≤ p.1 := by
    refine ((f.pairGrid g).cut_le_cut_iff (y.event_gt 0) (x.event_ge a)).mp ?_
    rw [y.cut_gt,x.cut_ge]; exact h
  refine integral_mono_ae ((y.integrable hg'.l1).const_mul _) ?_ ?_
  · exact x.integrable_mul y hf' hg'
  · filter_upwards [hs,y.ae_nn hg] with p hp h2
    rcases h2.eq_or_lt with h2|h2
    · rw [← h2,mul_zero,mul_zero]
    · exact mul_le_mul_of_nonneg_right (hp h2) h2.le

end Score
end OAI.NumberTheory.Langlands
