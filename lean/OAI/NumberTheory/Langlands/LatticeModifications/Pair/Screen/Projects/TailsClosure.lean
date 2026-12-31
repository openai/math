module

public import OAI.NumberTheory.Langlands.Format
public import OAI.NumberTheory.Langlands.UFrame.NSABasic
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.ScopeOps
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.ScopeAPI.ScopeClosure
import OAI.NumberTheory.Langlands.Serre.AbelClosure
import OAI.NumberTheory.Langlands.BUP.UltraClosure

/-! A width guarantee for the Solver display variant. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open Filter Topology

/-- Positivity at outer accuracy forces narrow width. -/
public theorem Screen.Projects.tails {C : TriCat.{0}} {P : Price C} {s : Format}
    {E : Ac.{0}} [Abel E] [Measured E] {R : Screen s C E} (h : R.Projects P)
    {I : Type} (U : UFrame I) (X : I → C)
    (phases : ∃ a b, ∀ᶠ i in U.f, P.Ioc a b (X i))
    (pos : ∀ l j, j ≠ 0 →
      Tendsto (fun i => len E (obs (R.view l) (X i) j)) U.f (𝓝 0)) :
    Tendsto (fun i => P.mass (P.upper (1 / 8) (X i))) U.f (𝓝 0) ∧
    Tendsto (fun i => P.mass (P.lower (-1 / 8) (X i))) U.f (𝓝 0) := by
  obtain ⟨D, _, rfl⟩ := h.enhanced
  have := ScopeAPI.proved
  have := BUP.law_closed
  let g := Gauge.one U
  have vanish (a : I → ℝ) : g.bar a = 0 ↔ Tendsto a U.f (𝓝 0) := by
    simpa [g, Gauge.one] using g.bar_eq_zero a
  let p : BUP.Prices (fun _ : I => D) := fun _ => P
  obtain ⟨S, hS⟩ := ScopeAPI.scope g p (fun _ => R) (fun _ => h)
  let x : g.Air p := ⟨X, phases⟩
  obtain ⟨a, b⟩ := hS.tails x ((S.pos_iff x).mpr fun l j hj =>
    (vanish _).mpr (pos l j hj))
  exact ⟨(vanish _).mp a, (vanish _).mp b⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
