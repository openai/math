module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Panel.Runway
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ButtonsWind

/-!
# Panel drives as pressed mixers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT


namespace Panel
open Supply Stamping
open scoped Ac

variable {J β α : Type} {B : Bench} {r : Graded B.N Grade} (P : Panel r J β)

def drum (d : β) (w : α → Finset J) (xs : List (J × β)) (Y : α → Tokens) :
    Turns r Y :=
  ⟨P.ped xs, fun j => P.drive d (w j) xs (Y j)⟩

lemma pressed (pw : Pairwise fun j k => Disjoint (P.word j) (P.word k))
    (d : β) (w : α → Finset J) (h : Pairwise fun j k => Disjoint (w j) (w k))
    (p : Stamping.Ticket r α)
    (ok : ∀ a, p (fun j => lit d (w j) a) _ (P.coupon a))
    {xs} (nodup : List.Nodup xs) (Y : α → Tokens)
    (eq : ∀ j, Y j = P.put xs d (w j)) :
    Pressed p (fun j => (keys xs d (w j)).card) (P.drum d w xs Y) := by
  induction xs generalizing Y with
  | nil =>
    simp only [put,bag,keys,List.not_mem_nil,Finset.filter_false,Finset.biUnion_empty] at eq
    rw [funext eq, show (fun j => (keys [] d (w j)).card) = 0 from by
      ext; simp [keys]]
    rw [show P.drum d w [] (fun _ => ∅) = Stamping.idle _ by simp [drum,drive,Stamping.idle,ped,body]]
    exact .idle

  | cons a xs ih =>
    obtain ⟨ha,nd⟩ := List.nodup_cons.mp nodup
    let s (j) := lit d (w j) a
    have clr : clear s := fun _ _ n => unlit (h n) _ _
    let V j := P.put xs d (w j)
    rw [show (fun j => (keys (a :: xs) d (w j)).card) =
        (fun j => (keys xs d (w j)).card) + inc s from funext fun _ => keys_card ha _ _,
      show P.drum d w (a :: xs) Y = Stamping.add (P.drum d w xs V) (P.coupon a) s Y by
        simp only [drum,drive,Stamping.add]; rfl]
    exact .add (ih nd _ (fun _ => rfl)) clr (ok a)
      (fun j => eq j ▸ P.join_cons pw d ha _)

variable [Finite J] [Finite β]

abbrev roll (d : β) (w : α → Finset J) :=
  P.drum d w (all J β) (fun j => P.bag (w j))

theorem roll_good (pw : Pairwise fun j k => Disjoint (P.word j) (P.word k))
    (d : β) (w : α → Finset J) (h : Pairwise fun j k => Disjoint (w j) (w k))
    {m : α → ℕ} (eq : ∀ j, (w j).card = m j) (pos : ∀ j, 0 < m j)
    (p : β → ButtonPass r)
    (ok : ∀ j d, B.rank (P.spark j d).carrier = 1 ∧ p d _ (P.spark j d)) :
    Pressed (fun _ A v => ∃ e, p e A v) m (P.roll d w) ∧
      ∃ v, (P.roll d w).Runs B.rank v ∧ ∀ j, (p d).Wreath (m j) _ (v j) := by
  let q : Stamping.Ticket r α := fun s A v =>
    B.rank v.carrier = 1 ∧ ∃ e, p e A v ∧ ∀ j, s j = true → e = d
  have qok (a : J × β) : q (fun j => lit d (w j) a) _ (P.coupon a) :=
    ⟨(ok ..).1, _, (ok ..).2, fun _ g => (lit_true.mp g).2⟩
  have pr : Pressed q m (P.roll d w) := by
    rw [show m = fun j => (keys (all J β) d (w j)).card from funext fun j => by rw [keys_all, eq]]
    exact P.pressed pw d w h q qok (Finset.nodup_toList _) _ (fun _ => by rw [put,keys_all])

  refine ⟨pr.mono ?_, pr.runs_each _ pos B.rank_tensor B.rank_unit (fun _ _ _ g => g.1) ?_⟩
  · rintro s A v ⟨-,e,z,-⟩
    exact ⟨e,z⟩
  · rintro j s A v ⟨-,e,z,m⟩ g
    exact m j g ▸ z

end Panel
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
