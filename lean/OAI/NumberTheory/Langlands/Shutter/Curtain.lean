module

public import OAI.NumberTheory.Langlands.Shutter.Strip
public import Mathlib.Order.ModularLattice

/-! Curtain identity in a modular lattice. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Shutter

variable {L : Type*} [Lattice L] [IsModularLattice L]

/-- Opposing filtrations A increasing, B decreasing on [a,b].
To show U is in the sum of A(x) ∩ B(x), it suffices that U ≤ A(b),
U ≤ B(a), and U ≤ A(x) + B(y) for all tiny steps [x,y].
-/
lemma curtain (A B : ℝ → L) {a b} (ab : a ≤ b)
    (ma : ∀ {x y}, a ≤ x → x ≤ y → y ≤ b → A x ≤ A y)
    (mb : ∀ {x y}, a ≤ x → x ≤ y → y ≤ b → B y ≤ B x)
    {U V : L} {d} (hd : 0 < d)
    (h : ∀ x y, a ≤ x → x ≤ y → y ≤ b → y - x < d → U ≤ A x ⊔ B y)
    (l : U ≤ B a) (r : U ≤ A b)
    (v : ∀ x, a ≤ x → x ≤ b → A x ⊓ B x ≤ V) :
    U ≤ V := by
  let P x := U ≤ (V ⊓ B x) ⊔ A x
  have imp : P b → P a := by
    refine Strip.bisect ⟨a,b,ab⟩ hd (fun i _ => P i.hi → P i.lo) ?_
      (fun _ _ ih jh k => ih (jh k))
    intro i e w k
    have g := h _ _ e.1 i.ok e.2 w
    have aa := ma e.1 i.ok e.2
    have bb := mb e.1 i.ok e.2
    refine (le_inf k g).trans ?_

    rw [sup_inf_assoc_of_le _ (inf_le_right.trans le_sup_right), inf_comm (A i.hi),
      sup_inf_assoc_of_le _ aa,inf_comm _ (A i.hi)]
    exact sup_le ((inf_le_inf_left _ bb).trans le_sup_left)
      (sup_le le_sup_right
        ((le_inf (v _ (e.1.trans i.ok) e.2) (inf_le_right.trans bb)).trans le_sup_left))
  refine (le_inf (imp (r.trans le_sup_right)) l).trans ?_
  rw [sup_inf_assoc_of_le _ inf_le_right]
  exact sup_le inf_le_left (v _ le_rfl ab)

end OAI.NumberTheory.Langlands.Shutter
