module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Boxes
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Music.Sessions
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Console.Wireup
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Receiver.Broadcast
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! # Performance from music -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open scoped Ac

open _root_.CategoryTheory Recording

variable {R : Route} {h : Colors (R.X 0)} {P : Partner (R.X 0) R.f}
variable {E : R.LastEdge} {F : Film E P h}
variable {D : Ac.{0}} [Tensor D] [Abel D] [Measured D]


variable {A : Blend R} {g : Prism R (E.L.obj A.val)}
variable {W U V : (R.X 1).Act} {N : (R.X 0).Act}
variable {K L : Type} [Fintype K] [Fintype L]


open Receiver

lemma Music.performs
    {n k N : ℕ} {p ε η ρ : ℝ}
    (m : Music F g n k p ε)
    (all : ∀ A : Blend R, band R (E.L.obj A.val))
    (room : RoomPP ρ (lengthR R F.B) p N)
    (pc : BudgetPP n η ρ ε) (he : 0 ≤ η) (pos : 0 ≤ ε) :
    Performs F g n η ρ N k := by
  obtain ⟨M,v,size,ok⟩ := m.sessions pos
  intro low _ b D _ _ _ _ _ d I u K L _ _ lc rc s t
  let r i : Receiver F D := ⟨d,b,u i,all⟩
  let X i := (r i).lhs A
  let B := d.right F.B
  let rel i : Sb (bip (X i ⊗ₒ B) (X i ⊗ₒ B)) :=
    ((r i).view g).rel (fun a => s i a) (fun a => t i a)
  have th (i) : ρ ≤ len D (X i ⊗ₒ B) :=
    low.trans (((r i).volume _).ge.trans ((len D).iso ((r i).seat A)).le)
  have card : Fintype.card Three = 3 := by simp [Three]
  refine Console.connect rel (fun i => ok (r i) (s i) (t i) lc rc)
    (fun j => Layout.map_valid (v j) d)
    (fun j => (d.right_len _).trans_le (size j))
    (card.trans_le room.high)
    ((by decide : 1 ≤ 3).trans room.high) ?_ ?_ ?_
  · intro i
    rw [card]
    push_cast
    exact room.first _ (by simpa only [len_tObj,B,d.right_len] using th i)
  · rw [card,d.right_len]
    push_cast
    exact room.second
  · intro i
    rw [card]
    norm_num only [Nat.cast_ofNat]
    exact pc.trans (mul_le_mul_of_nonneg_left (th i) he)

end OAI.NumberTheory.Langlands.LatticeModifications.Replay
