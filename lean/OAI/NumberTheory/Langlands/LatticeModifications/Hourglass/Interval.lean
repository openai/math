module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Turn

/-!
# Compact positive total widths
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hourglass

open Filter Supply PIT
open scoped Ac Topology

variable {I : Type} {l : Hardware I} {s : Station I} {M : Machine I}


/-- Uniform concentration around the stated label. -/
structure Close (s : Station I) (l : Hardware I) (p : Sheet M.N Idle) : Prop where
  usage : Usage s.U s.K s.F (mixed I) p.box.use
  term : ∀ᶠ i in s.U.f, ∀ j, deg (word ((p.box i).term j)) = ((p.box i).term j).g
  bound : ∃ c, ∀ᶠ i in s.U.f, weight M p.box i ≤ c
  tight : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in s.U.f, ∀ j,
    |((word ((p.box i).term j)).width l.col : ℝ) - p.tag.width l.col| < ε

theorem Turn.OpensFast.applies {y : Turn s l} {p : Sheet M.N Idle}
    {β} (o : y.OpensFast β p) (g : Close s l p) : l.Applies M s y.Y β p.box where
  allowed := g.usage.toAllowed
  spare := g.usage.spare
  disjoint := o.disjoint
  behind := o.behind
  term := g.term
  bound := g.bound
  positive := by
    let a : ℝ := p.tag.width l.col
    obtain ⟨δ,hδ,uδ⟩ := exists_rat_btwn
      (show (0 : ℝ) < (y.width + a) / 4 by exact div_pos o.positive (by norm_num))
    obtain ⟨R,hR⟩ := exists_rat_gt (y.width + a + 2 * δ)
    refine ⟨δ, R, by exact_mod_cast hδ, ?_⟩
    filter_upwards [g.tight δ hδ, Metric.tendsto_nhds.mp y.limit δ hδ] with i h k
    rw [Real.dist_eq] at k
    intro j
    specialize h j
    dsimp only
    rw [abs_lt] at h k
    constructor
    · rw [← Rat.cast_le (K := ℝ), Rat.cast_add]
      linarith only [uδ,hδ,h.1,k.1]
    · rw [← Rat.cast_le (K := ℝ), Rat.cast_add]
      linarith only [hR,h.2,k.2]

end OAI.NumberTheory.Langlands.LatticeModifications.Hourglass
