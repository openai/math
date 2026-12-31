module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.CorrPatch
public import OAI.NumberTheory.Langlands.RankedLimit
public import OAI.Combinatorics.Langlands.LatExpr
public import OAI.Combinatorics.Langlands.ScalesGap
import OAI.Combinatorics.Langlands.LatExpr.Value

/-!
# Direct-integral cell comparison
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scroll

open Combinatorics.Langlands

open Filter _root_.MeasureTheory Set Topology

variable {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {α β : Type*} [Lattice α] [Lattice β] [BoundedOrder β]
    [Ranked α] [Ranked β] [MetricSpace α] [RankMetric α]

/-- Frame identifying expression lengths in a scalar box with their
averages on a phase fiber. -/
structure Fiber (mask : Set G → β) (row : Set G → α → β) : Prop where
  scales {E} : MeasurableSet E → ScalesGap (vol E) (row E)
  inside (E x) : row E x ≤ mask E
  rank {E} : MeasurableSet E → ∀ x, rk (row E x) = vol E * rk x
  dis {E F} : MeasurableSet E → MeasurableSet F → Disjoint E F →
    mask E ⊓ mask F = ⊥ ∧ mask E ⊔ mask F ≤ mask (E ∪ F)
  zero : rk (⊥ : β) = 0

structure Micro (row : Set G → α → β) (x : G → α) (y : β) : Prop where
  continuous : Continuous x
  error (k) : ∀ ε > (0:ℝ), ∃ U ∈ 𝓝 k, ∀ E, MeasurableSet E → E ⊆ U →
    gap (row E (x k)) y ≤ vol E * ε

namespace Fiber

open MeasureTheory.Langlands

variable {mask : Set G → β} {r : Set G → α → β} (p : Fiber mask r)
include p

theorem lower {x : G → α} {y : β} (h : Micro r x y) :
    (∫ k, rk (x k) ∂haarProb G) ≤ rk y := by
  have c : Continuous (fun k => rk (x k)) := continuous_rk.comp h.continuous
  have i := c.integrable_of_hasCompactSupport (μ := haarProb G)
    (HasCompactSupport.of_compactSpace _)
  refine le_of_forall_pos_le_add (fun ε he => ?_)
  let P (E : Set G) :=
    (∫ k in E, rk (x k) ∂haarProb G) ≤ rk (mask E ⊓ y) + vol E * ε
  suffices a : P univ by
    unfold P at a
    rw [setIntegral_univ, vol_all, one_mul] at a
    exact a.trans (add_le_add (rk_mono inf_le_right) le_rfl)
  apply patch P
  · intro E F me mf d a b
    unfold P at *
    rw [setIntegral_union d mf i.integrableOn i.integrableOn, vol_union mf d, add_mul]
    obtain ⟨z,m⟩ := p.dis me mf d
    have u := rk_sup_add_rk_inf (mask E ⊓ y) (mask F ⊓ y)
    rw [inf_inf_inf_comm, z, bot_inf_eq, p.zero] at u
    have l : mask E ⊓ y ⊔ mask F ⊓ y ≤ mask (E ∪ F) ⊓ y :=
      sup_le (inf_le_inf_right _ (le_sup_left.trans m))
        (inf_le_inf_right _ (le_sup_right.trans m))
    linarith [rk_mono l]
  intro k
  obtain ⟨U,u,g⟩ := h.error k _ (half_pos he)
  have n : ∀ᶠ j in 𝓝 k, rk (x j) ≤ rk (x k) + ε/2 :=
    c.continuousAt (ge_mem_nhds (lt_add_of_pos_right _ (half_pos he)))
  refine ⟨_, inter_mem u n, fun E me sub => ?_⟩
  have a : (∫ j in E, rk (x j) ∂haarProb G) ≤
      ∫ _ in E, rk (x k) + ε/2 ∂haarProb G :=
    setIntegral_mono_on i.integrableOn (integrable_const _) me (fun _ m => (sub m).2)
  apply a.trans
  rw [setIntegral_const, smul_eq_mul]
  have b := g E me (sub.trans inter_subset_left)
  rw [gap, p.rank me] at b
  change vol E * _ ≤ _
  linarith [rk_mono (inf_le_inf_right y (p.inside E (x k)))]

variable {ι : Type*} (x : G → ι → α) (y : ι → β)
variable (h : ∀ i, Micro r (fun k => x k i) (y i))
include h

theorem expr (e : LatExpr ι) :
    Micro r (fun k => e.eval (x k)) (e.eval y) := by
  let : TopologicalLattice α := RankMetric.topologicalLattice α
  induction e with
  | leaf i => exact h i
  | sup a b ha hb =>
    refine ⟨ha.continuous.sup hb.continuous, fun k ε he => ?_⟩
    obtain ⟨U,u,g⟩ := ha.error k _ (half_pos he)
    obtain ⟨V,v,l⟩ := hb.error k _ (half_pos he)
    refine ⟨_, inter_mem u v, fun E m sub => ?_⟩
    simp only [LatExpr.eval_sup, (p.scales m).sup]
    apply le_trans (le_trans (le_add_of_nonneg_right (gap_nonneg ..)) (gap_sup_add_gap_inf ..))
    linarith [g E m (sub.trans inter_subset_left),l E m (sub.trans inter_subset_right)]
  | inf a b ha hb =>
    refine ⟨ha.continuous.inf hb.continuous, fun k ε he => ?_⟩
    obtain ⟨U,u,g⟩ := ha.error k _ (half_pos he)
    obtain ⟨V,v,l⟩ := hb.error k _ (half_pos he)
    refine ⟨_, inter_mem u v, fun E m sub => ?_⟩
    simp only [LatExpr.eval_inf, (p.scales m).inf]
    apply le_trans (le_trans (le_add_of_nonneg_left (gap_nonneg ..)) (gap_sup_add_gap_inf ..))
    linarith [g E m (sub.trans inter_subset_left),l E m (sub.trans inter_subset_right)]

theorem average (rank : ∀ k i, rk (x k i) = rk (y i)) (e : LatExpr ι) :
    rk (e.eval y) = ∫ k, rk (e.eval (x k)) ∂haarProb G := by
  refine (LatExpr.Modular.unique (c := fun a => ∫ k, rk (a.eval (x k)) ∂haarProb G)
    ?_ (LatExpr.modular_rk y) ?_ (fun a => p.lower (p.expr x y h a)) e).symm
  · intro a b
    have i (e : LatExpr ι) : Integrable (fun k => rk (e.eval (x k))) (haarProb G) :=
      (continuous_rk.comp (p.expr x y h e).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← integral_add (i _) (i _), ← integral_add (i _) (i _)]
    simp only [LatExpr.eval_sup, LatExpr.eval_inf, rk_sup_add_rk_inf]
  · intro i
    simp [rank]

theorem average_gap [OrderTop α] (top : rk (⊤ : β) = rk (⊤ : α))
    (rank : ∀ k i, rk (x k i) = rk (y i)) (e : LatExpr ι) :
    gap ⊤ (e.eval y) = ∫ k, gap ⊤ (e.eval (x k)) ∂haarProb G := by
  simp only [gap, top_inf_eq]
  have i : Integrable (fun k => rk (e.eval (x k))) (haarProb G) :=
    (continuous_rk.comp (p.expr x y h e).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [top, p.average x y h rank, integral_sub (integrable_const _) i]
  simp

end Fiber
end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scroll
