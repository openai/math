module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Tune.Measure
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Event.Cluster

/-!
# In-box measurements
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

namespace Series

variable {t : Terrain} {D : Series t} {I : Type} [Finite I]

lemma horiz_pile {x : I → D.F} (h : ∀ i, D.Horiz (x i)) : D.Horiz (pile x) :=
  pile_ind D.horiz_bot (fun _ _ => Horiz.sup) h

lemma horiz_knot {x : I → D.F} (h : ∀ i, D.Horiz (x i)) : D.Horiz (knot x) :=
  knot_ind D.horiz_top (fun _ _ => Horiz.inf) h

def Flat (D : Series t) (e : Event D.F) := D.Horiz e.yes ∧ D.Horiz e.no

lemma Flat.flip {e : Event D.F} (h : D.Flat e) : D.Flat eᶜ := ⟨h.2,h.1⟩

lemma Flat.proj {e : Event D.F} (h : D.Flat e) {x} (k : D.Horiz x) :
    D.Horiz (e.proj x) := (k.sup h.2).inf h.1

lemma flat_whole {e : I → Event D.F} (n : Event.Net e) (h : ∀ i, D.Flat (e i)) :
    D.Flat n.whole := ⟨horiz_knot (fun i => (h i).1), horiz_pile (fun i => (h i).2)⟩

end Series

namespace Tune

variable {t : Terrain} {R : Type} [CommRing R] [Finite R] {Q : Quest t R}
  (a : Tune Q)

abbrev Sub := Block R a.c.k

def O (p : a.Player) : a.Meter := fun i => (a.x i p).O
def secret (p : a.Player) : a.Meter := fun i => (a.C i p).H
def X (p : a.Player) (A : a.Sub) : a.Meter := fun i => (a.C i p).X A
def D (p : a.Player) (v : Q.Row) (h : Bool) : a.Meter := fun i => (a.C i p).D (a.row v) 0 h

def Solo (p : a.Player) (P : a.Meter) : Prop :=
  ∀ i, ∃ Y, Biscore.push Y (a.gate i p).fone = P i

lemma soloO (p) : a.Solo p (a.O p) := fun _ => ⟨_,rfl⟩

lemma soloX (p A) : a.Solo p (a.X p A) := fun _ => ⟨_,rfl⟩

lemma soloD (p v h) : a.Solo p (a.D p v h) := fun _ => ⟨_,rfl⟩

lemma soloH (p) : a.Solo p (a.secret p) := fun _ => ⟨_,rfl⟩

def heat (p : a.Player) (z : ℝ) (i : ℕ) := z*a.unit i p

def fee (p) := a.bin (a.O p) (a.heat p a.c.u)

def peg (p) := a.see fun i => (a.C i p).pivot (a.unit i p) (a.heat p a.e i)

def note (p) (v) := a.see fun i => a.trial i p v

lemma fee_flat (p) : a.scene.Horiz (a.fee p) :=
  a.see_flat (fun i => (a.sharp i p).offset _)

lemma peg_flat (p) : a.scene.Horiz (a.peg p) :=
  a.see_flat (fun i => (a.sharp i p).play.pivot ..)

lemma note_fee (p v) : a.note p v ≤ a.fee p :=
  a.zoom.monotone fun _ => inf_le_left

lemma note_peg (p v) : a.note p v ≤ a.peg p :=
  a.zoom.monotone fun _ => inf_le_right.trans inf_le_left

lemma part_note (v p) : a.part v ≤ a.note p v :=
  a.zoom.monotone fun i => a.pass_le i v p

variable {p q : a.Player} {z w : ℕ → ℝ} {P P' : a.Meter}

lemma flatX (p A) : a.scene.Flat (a.ask (a.X p A) z) :=
  a.ask_flat (fun i => (a.sharp i p).play.X _)

lemma flatH (p) : a.scene.Flat (a.ask (a.secret p) z) :=
  a.ask_flat (fun i => (a.sharp i p).play.H)

lemma peg_splits (h : ∀ i A, A ≤ block {.z,.j} → (P i).Comm (a.X p A i)) :
    (a.ask P z).Splits (a.peg p) :=
  a.ask_splits (fun i => Biscore.splits_iInf fun _ => Biscore.splits_iInf fun e =>
    ((h i _ e).1 _).inf ((h i _ e).2 _))

variable {a}

lemma Solo.neg (h : a.Solo p P) : a.Solo p (-P) := by
  intro i
  obtain ⟨y,e⟩ := h i
  exact ⟨-y,congrArg Neg.neg e⟩

lemma Solo.comm (h : a.Solo p P) (k : a.Solo q P') (ne : p ≠ q) :
    (a.ask P z).Comm (a.ask P' w) := by
  refine a.ask_comm (fun i => ?_)
  obtain ⟨y,e⟩ := h i
  obtain ⟨x,f⟩ := k i
  rw [← e, ← f]
  exact y.comm_leftHom (a.apart i ne).music x

lemma Solo.fee (h : a.Solo p P) (ne : p ≠ q) : (a.ask P z).Splits (a.fee q) :=
  (h.comm (a.soloO q) ne).1

lemma Solo.peg (h : a.Solo p P) (ne : p ≠ q) : (a.ask P z).Splits (a.peg q) := by
  refine a.ask_splits (fun i => ?_)
  obtain ⟨y,e⟩ := h i
  rw [← e,C,x,Blade.push_C, Chamber.pivot_push]
  exact y.splits_leftHom (a.apart i ne).music _

lemma Solo.note (h : a.Solo p P) (ne : p ≠ q) (v) : (a.ask P z).Splits (a.note q v) := by
  refine a.ask_splits (fun i => ?_)
  obtain ⟨y,e⟩ := h i
  rw [← e,a.trial_gate]
  exact y.splits_leftHom (a.apart i ne).music _

variable (a)

lemma flatX' (p A) : a.scene.Flat (a.ask (-a.X p A) z) :=
  a.ask_flat (fun i _ h => (a.sharp i p).play.X _ (Or.symm h))

lemma flatH' (p) : a.scene.Flat (a.ask (-a.secret p) z) :=
  a.ask_flat (fun i _ h => (a.sharp i p).play.H (Or.symm h))

end Tune

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
