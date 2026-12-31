module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Film
public import OAI.NumberTheory.Langlands.FullSub.ModuleFullSub
public import OAI.NumberTheory.Langlands.AF.Scales

/-! # Full-year actions -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ocarina

open PIT
open scoped Ac

/-- Action on a film heart, scaling at standard rate and preserving depth. -/
structure Motor (p : Film) (N : Ac.{0}) [Tensor N] [Abel N] [Measured N] where
  t : ActionA p.C N
  coherent : t.Coherent
  scales (a) : (t.right a).Scales (len N a)
  depth (a X) : (t.right a).map (p.depth X) = p.depth (t X a)

namespace Motor

variable {p : Film} {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
  (w : Motor p N)

theorem clear {X} (h : p.Clear X) (a) : p.Clear (w.t X a) := by
  unfold Film.Clear at *
  rw [← w.depth, h, AF.map_zero]

def short : ActionA p.Short.C N := p.clear.action w.t w.clear

theorem short_coherent : w.short.Coherent :=
  p.clear.action_coherent w.clear w.coherent

theorem short_scales (a : N) : (w.short.right a).Scales (len N a) where
  exact := p.clear.action_exact_right w.clear a (w.scales a).exact
  nonneg := (len N).nonneg a
  len_mul X := by
    rw [p.length,p.length,mul_left_comm (len N a),← (w.scales a).len_mul]
    rfl

end Motor
end OAI.NumberTheory.Langlands.LatticeModifications.Ocarina
