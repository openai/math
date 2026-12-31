module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Coffer
public import OAI.NumberTheory.Langlands.LatticeModifications.Subunion.Board

/-!
# Setting out trays

Script support from a finite family of paired depths.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter

open Subunion Collapse

variable {α : Type}
variable {R : Roster} {S : Shape R}
variable {σ τ : Type} [Finite σ] [Finite τ]
variable {P : Counter S σ} {Q : Counter S τ}
variable (a : Regalia α)
variable (x : α → σ → ℝ) (y : α → τ → ℝ)
variable {d : ℕ+}

def Coffer.post (c : P.Coffer d) : Post a P.desk :=
  ⟨fun i => P.hor (x i), c.w, c.v⟩

lemma Coffer.link (k : P.desk.Hom Q.desk) {p : P.Coffer d} {q : Q.Coffer d}
    (h : k.depth p.v = q.v ∧ k.depth p.w = q.w)
    (eq : ∀ i, Q.desk.ZeroOn [Q.desk.top]
      (k.poly (P.desk.deriv (P.hor (x i))) - Q.desk.deriv (Q.hor (y i)))) :
    (p.post a x).Link (q.post a y) k := by
  unfold Coffer.post
  refine ⟨?_, ?_, eq, ?_⟩
  · dsimp only
    rw [h.2]
  · dsimp only
    rw [h.1]
  · dsimp only [Post.fee]
    rw [k.poly_deriv, ← k.v, h.1, sub_self]
    exact .zero _

variable {J : Type} (c : Set J → Q.Coffer d)

def tray : Board a Q.desk J :=
  ⟨fun i => Q.hor (y i), fun s => (c s).w, fun s => (c s).v⟩


lemma fee_split (Q : Counter S τ) (x y : Q.E) :
    Q.desk.ZeroOn [Q.desk.top]
      (Q.desk.deriv (Q.desk.v (x+y)) - (Q.desk.deriv (Q.desk.v x) + Q.desk.deriv (Q.desk.v y))) := by
  have eq (v w z) : Q.desk.deriv z - (Q.desk.deriv v + Q.desk.deriv w) =
      Q.desk.deriv (z-(v+w)) := by
    simp only [Desk.deriv,map_sub,map_add]
  rw [eq]
  refine .line ?_
  rw [desk_trivial,map_sub,map_add,H_v,H_v,H_v,map_add,map_add,sub_self]
  intro _ _ _ _ _ _
  exact map_zero _

lemma tray_valid
    (h : ∀ s t, Disjoint s t →
      ((c (s ∪ t)).v = (c s).v + (c t).v ∧ (c s).w = (c (s ∪ t)).w + (c t).v) ∧
      Q.desk.apart (c s).v (c t).v) :
    (tray a y c).Valid := by
  refine ⟨fun s => (c s).covers, fun {s t} dis => ?_⟩
  obtain ⟨⟨v,w⟩,apart⟩ := h s t dis
  refine ⟨apart,?_,?_,?_,?_,?_,?_⟩ <;> dsimp only [Post.fee,Board.post,tray]
  · rw [v]
  · rw [v]; exact Dom.left ..
  · rw [w]
  · rw [w]; exact Dom.left ..
  · rw [w]; exact Dom.right ..
  · rw [v]
    exact fee_split ..

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter
