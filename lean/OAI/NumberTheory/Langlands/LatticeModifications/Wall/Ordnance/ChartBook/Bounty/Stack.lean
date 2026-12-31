module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.CarryBack

/-! # Composites of backs -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty

open _root_.CategoryTheory DG Lab

variable {R : Roster} {S : Shape R}
  {A : Ordnance S} {σ : Type} [Finite σ]

variable {b : A.ChartBook σ} {V W Z : Venue (orthant σ)}
  {q : b.Bounty Z} {T : Tariff}

theorem Stable.stack (h : q.Stable T) (F : V.C ⟶ W.C) (G : W.C ⟶ Z.C) (u v : ℝ) :
    Carries (q.back (F ≫ G) (u * v)) (q.back G v) F u :=
  fun _ a _ hs => ((h.isCharge a hs).collect_comp ..).symm

theorem Pays.stack_one (h : q.Pays T) (F : V.C ⟶ W.C) (G : W.C ⟶ Z.C) (u : ℝ) :
    Carries (q.back (F ≫ G) u) (q.back G 1) F u := by
  simpa only [mul_one] using h.toStable.stack F G u 1

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty
