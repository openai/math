module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Cube
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Core
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterWind
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Cord
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.WindingsDraft

/-!
# Crest of swell
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications

open PIT Supply Cache.Freight
open scoped Topology

namespace Cuisine.Swell

variable {I : Type} {M : Machine I} {s : Station I} {p : Lamps M}
  {x a y m c} (w : Swell M s x a y m c)

include w

lemma crest (pad : s.pad = 0) {vol}
    (pos : Positive s.U s.K s.F s.s M.book (fun i => (p i).cost) vol) :
    Tendsto (fun i => (M.bench i).rank (M.value a i)) s.U.f
      (𝓝 (c * vol (fun k => (x k : ℝ)))) := by
  have H := (Sack.ofSheet_valid w.marked w.mass).sailed pad.ge
  refine H.rank_limit w.white.nonneg ?_ pos
  exact tendsto_pi_nhds.mpr fun k =>
    (Rat.continuous_coe_real.tendsto _).comp
      (tendsto_pi_nhds.mp w.marked.approaches.tendsto k)

lemma value_bound (pad : s.pad = 0) (f : Foundation s p) :
    ∃ b, ∀ᶠ i in s.U.f, (M.bench i).rank (M.value a i) ≤ b := by
  obtain ⟨_, pos⟩ := f.positive
  exact bounded_above (w.crest pad pos)

lemma load_grown (pad : s.pad = 0) (f : Foundation s p)
    {H : Hedge M} (u : H.st.U = s.U) {v} (g : H.Grown v) : H.Grown (load a v) where
  usage := g.usage
  width := g.width
  bound := by
    obtain ⟨b, vb⟩ := w.value_bound pad f
    rw [← u] at vb
    obtain ⟨c, vc⟩ := g.bound
    refine ⟨c * b, ?_⟩
    filter_upwards [vb, vc] with i hb hc
    exact (Bench.rank_tensor _ _ _).le.trans (mul_le_mul hc hb (Bench.rank_nonneg ..)
      ((Bench.rank_nonneg ..).trans hc))



lemma crest_fits (pad : s.pad = 0) (f : Foundation s p)
    (one : ∀ i, (p i).eye.scale = 1) :
    (plank s.U p).ok (glow p a) := by
  obtain ⟨b, h⟩ := w.value_bound pad f
  refine ⟨b, ?_⟩
  filter_upwards [h] with i hi
  refine ((p i).eye.len_eval _).le.trans ?_
  rw [one, one_mul]
  exact hi

end Cuisine.Swell

end OAI.NumberTheory.Langlands.LatticeModifications
