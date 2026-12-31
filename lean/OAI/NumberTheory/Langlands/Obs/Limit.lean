module

public import OAI.NumberTheory.Langlands.Obs.Relation
public import OAI.NumberTheory.Langlands.RankPP.Ranked
import OAI.NumberTheory.Langlands.RankedLimit
import OAI.NumberTheory.Langlands.RankPP.RankLip
import Mathlib.Topology.Sequences

/-!
# Observations via density
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Obs

open Filter Topology

variable {C : Ac} {S T : RankPP C ℝ} {X : C}

def closing {S T : RankPP C ℝ} (R : ∀ {X}, S.pred X → T.pred X → Prop)
    {X} (p : S.pred X) (q : T.pred X) : Prop :=
  (p,q) ∈ closure {z | R z.1 z.2}

variable {R : ∀ {X}, S.pred X → T.pred X → Prop}

theorem closing_of_rel {p : S.pred X} {q} (h : R p q) : closing R p q :=
  subset_closure h

namespace IsRel

variable {s : ℝ} (h : IsRel S T s R)
include h

theorem close : IsRel S T s (closing R) where
  nonneg := h.nonneg
  bot := closing_of_rel h.bot
  top := closing_of_rel h.top
  len := by
    intro X p q hp
    have hc : IsClosed {z : S.pred X × T.pred X | rk z.2 = s * rk z.1} :=
      isClosed_eq (continuous_rk.comp continuous_snd)
        (continuous_const.mul (continuous_rk.comp continuous_fst))
    exact closure_minimal (fun _ hz => h.len hz) hc hp
  map_sup := by
    intro X Y f p q p' q' hp hp'
    have hc : IsClosed {z : (S.pred X × T.pred X) × (S.pred Y × T.pred Y) |
        rk (T.map f z.1.2 ⊔ z.2.2) ≤ s * rk (S.map f z.1.1 ⊔ z.2.1)} := by
      have := RankMetric.topologicalLattice (S.pred Y)
      have := RankMetric.topologicalLattice (T.pred Y)
      exact isClosed_le
        (continuous_rk.comp (((T.continuous_map f).comp continuous_fst.snd).sup
          continuous_snd.snd))
        (continuous_const.mul (continuous_rk.comp
          (((S.continuous_map f).comp continuous_fst.fst).sup continuous_snd.fst)))
    have hz : ((p,q),(p',q')) ∈ closure ({z | R z.1 z.2} ×ˢ {z | R z.1 z.2}) :=
      by rw [closure_prod_eq]; exact ⟨hp,hp'⟩
    exact closure_minimal (fun _ ha => h.map_sup f ha.1 ha.2) hc hz

theorem close_exists [T.Complete] {p : S.pred X}
    (hp : p ∈ closure {x | ∃ y, R x y}) : ∃ q, closing R p q := by
  obtain ⟨x,hx,hlim⟩ := mem_closure_iff_seq_limit.mp hp
  choose y hy using (show ∀ n, ∃ y, R (x n) y from hx)
  have hyc : CauchySeq y := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hs : 0 < s+1 := add_pos_of_nonneg_of_pos h.nonneg zero_lt_one
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq (ε/(s+1)) (div_pos hε hs)
    refine ⟨N, fun m hm n hn => ?_⟩
    calc
      dist (y m) (y n) ≤ s * dist (x m) (x n) := by
        rw [S.dist_eq, T.dist_eq]
        exact h.dist_le (hy m) (hy n)
      _ ≤ (s+1) * dist (x m) (x n) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg
      _ < ε := (lt_div_iff₀' hs).mp (hN m hm n hn)
  obtain ⟨q,hq⟩ := cauchySeq_tendsto_of_complete hyc
  exact ⟨q, mem_closure_of_tendsto (hlim.prodMk_nhds hq)
    (Eventually.of_forall fun n => hy n)⟩

variable [T.Complete] (hd : ∀ X, Dense {x : S.pred X | ∃ y, R x y})

/-- Construct the observation from a dense set of witnesses. -/
noncomputable def extend : Obs S T :=
  h.close.obs fun _ p => h.close_exists (hd _ p)

theorem extend_closing (p : S.pred X) : closing R p ((h.extend hd).sp p) :=
  h.close.obs_rel _ p

theorem extend_eq {p : S.pred X} {q} (hp : R p q) : (h.extend hd).sp p = q :=
  h.close.obs_eq _ (closing_of_rel hp)

@[simp] theorem extend_scale : (h.extend hd).scale = s := rfl

end IsRel
end OAI.NumberTheory.Langlands.Obs
