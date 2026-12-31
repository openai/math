module

public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Guys
public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Hall
import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Lines
import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.NearClosure
import OAI.NumberTheory.Langlands.DG.DeepClose
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.GridClosure

/-!
# Closure: common tether identifications
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

open Supply Emission
variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable {P : Bonus.Port K T} {s : ℕ → ℕ} {π : (I → Tokens) → Prop}

theorem Hall.guy (h : Hall P s)
    (a : (stock P π).Arsenal s) (q : Joint P π)
    (one : (small P).test.rank q.left = 1) : Guy P π s q := by
  have := DG.roofLaw
  have := PIT.gridLaw
  obtain ⟨c,f,l,r,v,w,t⟩ := (h.showAt a).line h.press q.domestic q.official one
  exact ⟨c,f,l,r,w,v,t⟩

omit [Serre.Available] in
theorem GuysLaw.proved : GuysLaw := by
  exact ⟨fun P _ _ _ h _ a => (hall P h).guy a⟩

end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
