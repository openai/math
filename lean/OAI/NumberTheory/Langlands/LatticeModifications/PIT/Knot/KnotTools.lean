module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Knot
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire
import OAI.NumberTheory.Langlands.LatticeModifications.Whisk
import OAI.NumberTheory.Langlands.LatticeModifications.Shank

/-! # Tools at the stamp -/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Knot
open Rollout (edge ray add Held)
open scoped Ac

variable {I : Type} (M : Machine I) (i : I)
local notation "B" => M.bench i
local notation "N" => M.N i
local notation "R" => M.R i

section

variable {s t : Atom (M.N i) Grade} (f : Ent (M.R i) (M.bench i).A s t) (x : Atom (M.N i) Grade)

abbrev box : Mat R (B).A (.single s) (.single t) := fun _ _ => f
abbrev packed (p) := ((box M i f).wr (.single x)).wr p

lemma edit_eq (p) : edit M i f x p = M.fire i (packed M i f x p) := rfl

lemma held {r} (h : (B).s.Supports r f.arr) : Held M i r ((box M i f).wr (.single x)) := by
  have aux {g k : Grade} {u v : N} (c : Car R (B).A g u v) (e : g = k)
      (w : (B).s.Supports r c.arr) :
      (B).s.Supports r (c.regrade e).arr := by cases e; exact w
  rintro ⟨⟨⟩,⟨⟩⟩ ⟨⟨⟩,⟨⟩⟩
  rw [Mat.wr_same,Ent.wr]
  exact aux _ _ (((B).s.supports_passive _ _).seq
    (((h.wl _).seq ((B).s.supports_passive _ _)).seq ((B).s.supports_passive _ _)))

end

section diag
variable (g : Grade) (x : Atom (M.N i) Grade) (p : Pkt (M.N i) Grade) {a b : M.N i}
  (u : (M.bench i).Arr a b)

lemma off (j k : Pos M i p) (h : j ≠ k) :
    (packed M i (add M i g u) x p).at j k = 0 := by
  obtain ⟨⟨⟨⟩,⟨⟩⟩,v⟩ := j
  obtain ⟨⟨⟨⟩,⟨⟩⟩,w⟩ := k
  exact Mat.wr_ne _ _ _ _ (fun e ↦ h (congrArg _ e))

lemma diag (j : Pos M i p) :
    ((packed M i (add M i g u) x p).at j j).eval = col M i g x p u j := by
  obtain ⟨⟨⟨⟩,⟨⟩⟩,v⟩ := j
  rw [packed,Mat.wr_same,Mat.wr_same]
  change (((add M i g u).wr x).wr (p.term v)).eval = _
  rw [add,Ent.wr_ofEq,Ent.wr_ofEq,Ent.ofEq,Ent.eval,Car.act_regrade]
  exact Car.act_pure ..

end diag

lemma facts : Facts M i where
  slide_one {s t x y} f g p r h k := by
    have c : (box M i f).Commute (box M i g) :=
      fun _ _ _ _ => h.commute k disjoint_compl_left
    rw [edit_eq,edit_eq]
    change _ ≫ₐ M.fire i (((box M i g).wl (.single t)).wr p) =
      M.fire i (((box M i g).wl (.single s)).wr p) ≫ₐ _
    rw [packed,packed,← M.fire_seq,← M.fire_seq,← Mat.wr_seq,← Mat.wr_seq,c.interchange]
  slide_two f x _ _ g r h k := by
    have c : ((box M i f).wr (.single x)).Commute g := fun j l m n =>
      (held M i f x h j l).commute (k m n) disjoint_compl_left
    rw [edit_eq,edit_eq,ray,ray,packed,packed,← M.fire_seq,← M.fire_seq,c.interchange]
  post_add g x p _ _ u j := by
    rw [edit_eq,post,M.into_fire]
    erw [Finset.sum_eq_single j]
    · rw [diag]
    · intro _ _ n
      rw [off _ _ _ _ _ _ _ _ (Ne.symm n),Ent.eval_zero,Mor.zero_seq]
    · exact fun h => False.elim (h <| Finset.mem_univ _)

public theorem tools : Tools := ⟨fun _ _ => facts ..⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Knot
