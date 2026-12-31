module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Shift
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Tile
import OAI.MeasureTheory.Langlands.MeasurePatch
import OAI.NumberTheory.Langlands.LengthRanked

/-!
# Patching phase cells
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

open MeasureTheory.Langlands

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac

open _root_.MeasureTheory

variable {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

omit [IsTopologicalGroup G] in
theorem patch (p : Set G → Prop)
    (union : ∀ ⦃E F⦄, MeasurableSet E → MeasurableSet F → Disjoint E F → p E → p F → p (E ∪ F))
    (loc : ∀ k, ∃ U ∈ 𝓝 k, ∀ E, MeasurableSet E → E ⊆ U → p E) :
    p univ := by
  rw [← (sdiff_empty : univ \ (∅ : Set G) = univ)]
  apply MeasurePatch.chain_compact (fun E F => p (F \ E))
  · intro A B C ha hb hc ab bc h h'
    rw [show C \ A = (B \ A) ∪ (C \ B) by grind]
    exact union (hb.diff ha) (hc.diff hb) (by grind) h h'
  · intro A _
    obtain ⟨U,_,h⟩ := loc 1
    simpa using h ∅ .empty (empty_subset _)
  · intro k
    obtain ⟨U,hu,h⟩ := loc k
    exact ⟨U,hu,fun _ _ ha hb _ => h _ (hb.diff ha)⟩

variable {E F : Set G}

theorem vol_union (hf : MeasurableSet F) (hd : Disjoint E F) :
    vol (E ∪ F) = vol E + vol F :=
  measureReal_union hd hf

theorem vol_nonneg (E : Set G) : 0 ≤ vol E := measureReal_nonneg

theorem vol_all : vol (univ : Set G) = 1 := by simp [vol]

variable {B : Base} [B.R.NeutralTensor]
variable {D : B.R.wires.SubRightAct (TimeGroup G)}

variable {A : B.R.N} {Y : NC A}

omit [BorelSpace G] [CompactSpace G] [IsTopologicalGroup G] in
theorem near (hd : IsCover B D) (A : B.R.N) (Y : NC A) (k : G) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ u in 𝓝 k, dist (turn D A (kLift u) Y) (turn D A (kLift k) Y) ≤ ε := by
  have c : Continuous (fun u => turn D A (kLift u) Y) :=
    (continuous_turn hd.continuous).comp (continuous_const.prodMk continuous_id)
  exact c.continuousAt (Metric.closedBall_mem_nhds _ he)

variable {C : B.R.N} (s : Stage B D C)

theorem Stage.strip_union (t) (h : Member D A Y)
    (he : MeasurableSet E) (hf : MeasurableSet F) (hd : Disjoint E F) :
    s.strip t A Y (E ∪ F) = s.strip t A Y E ⊔ s.strip t A Y F := by
  refine Eq.symm (eq_of_le_of_rk_ge ?_ ?_)
  · unfold strip
    rw [s.film_union _ he hf, (wr_scales ..).sup]
    exact sup_le (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right)
  · have m := rk_sup_add_rk_inf (s.strip t A Y E) (s.strip t A Y F)
    have r : s.strip t A Y E ⊓ s.strip t A Y F = ⊥ := by
      unfold strip
      rw [inf_inf_inf_comm, ← (wr_scales ..).inf, ← s.film_inter _ he hf, hd.inter_eq,
        s.film_empty, wr_bot, inf_bot_eq]
    rw [r, Sb.rk_bot, add_zero, s.size_strip t h he, s.size_strip t h hf] at m
    rw [m, s.size_strip t h (he.union hf), vol_union hf hd, add_mul]

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify
