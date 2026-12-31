module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Swarm
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire
import OAI.NumberTheory.Langlands.LatticeModifications.Whisk
import OAI.NumberTheory.Langlands.Stored.Active

/-!
# Moving annual tapes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

section

variable {N C : Ac.{0}} [Tensor N] {F : AF N C} {A : Active F}
  {T : Store.{0}} (d : Stored T A) (m : T.Move)
  {G : Type} [AddCommGroup G] {R : Graded N G}
  {g h : G} {X Y : N} {x y : Atom N G}

namespace Car

def spun (f : Car R A g X Y) : Car R A g X Y :=
  .mk (d.move m f.arr)

lemma spun_zero : spun d m (0 : Car R A g X Y) = 0 :=
  d.move_zero _ _ _

lemma spun_regrade (f : Car R A g X Y) (e : g = h) :
    spun d m (f.regrade e) = (f.spun d m).regrade e := by
  subst h; rfl

lemma spun_whiskR (f : Car R A g X Y) (Z) :
    spun d m (f.whiskR Z) = (f.spun d m).whiskR Z := by
  simp [spun, whiskR, whiskL, d.move_seq,d.move_wl,d.move_passive]

end Car

lemma Ent.spun_wr (f : Ent R A x y) (z) :
    (f.wr z).spun d m = Ent.wr (x:=x) (y:=y) (f.spun d m) z := by
  simp [Ent.wr, Car.spun_regrade,Car.spun_whiskR]

namespace Mat

variable {p q : Pkt N G}

def spun (f : Mat R A p q) : Mat R A p q :=
  fun i j => (f.at i j).spun d m

lemma spun_at (f : Mat R A p q) (i j) :
    (f.spun d m).at i j = (f.at i j).spun d m := rfl

lemma spun_wr (f : Mat R A p q) (r) :
    (f.wr r).spun d m = (f.spun d m).wr r := by
  apply Mat.ext
  rintro ⟨i,j⟩ ⟨k,l⟩
  rw [spun_at]
  by_cases h : j = l
  · subst l
    rw [Mat.wr_same, Mat.wr_same, Ent.spun_wr]; rfl
  · rw [Mat.wr_ne _ _ _ _ h, Mat.wr_ne _ _ _ _ h, Car.spun_zero]

end Mat

lemma Ent.spun_eval (f : Ent R A x y) :
    eval (x:=x) (y:=y) (f.spun d m) = d.move m f.eval := by
  rw [eval, eval, Car.act, Car.act, d.move_seq, d.move_wr,d.move_passive]
  rfl

end

namespace PIT

variable {I : Type} {M : Machine I}
  (m : ∀ i, (M.bench i).S.Move)
  {a b : Batch M.N} (f : Tape M a b)

namespace Tape

def spun : Tape M a b :=
  fun i => (f.val i).spun (M.bench i).s (m i)

lemma spun_wr (c) : (f.wr c).spun m = (f.spun m).wr c :=
  funext fun i => Mat.spun_wr _ _ (f.val i) _

lemma spun_fire (i) :
    M.fire i ((f.spun m).val i) = (M.bench i).s.move (m i) (M.fire i (f.val i)) := by
  apply M.fire_ext
  intro j k
  have h := congrArg ((M.bench i).s.move (m i)) (M.fire_cell i (f.val i) j k)
  rw [Stored.move_seq, Stored.move_seq, Stored.move_passive,Stored.move_passive,
    ← Ent.spun_eval] at h
  exact h

end Tape

end PIT

end OAI.NumberTheory.Langlands.LatticeModifications
