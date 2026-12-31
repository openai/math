module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict.Relief
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict.Breeze

/-! # Relief obeys push law -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict

open _root_.CategoryTheory

variable {I D ι : Type} [AddCommGroup D] {M : Machine I} (e : Edict M D ι)

variable {e}

theorem Bends.law (h : e.Bends) {A : Type} [AddCommMonoid A]
    (b : A →+ D) (m : ∀ d, e.head.eff (b d)) :
    Test.Push.Law (fun d => e.relief (b d)) where
  zero := by
    have z := m 0
    rw [map_zero] at *
    rw [h.relief z]
    exact h.toLeans.fly_zero z
  add x y := by
    have z := m (x+y)
    rw [map_add] at *
    rw [h.relief z, h.relief (m x), h.relief (m y)]
    exact h.toLeans.fly_add (m x) (m y) z
  comm x y := by
    rw [h.relief (m x), h.relief (m y)]
    exact h.toLeans.fly_comm (m x) (-(b y))
  self x p := by
    rw [h.relief (m x)]
    exact h.toLeans.fly_self (m x) p

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict
