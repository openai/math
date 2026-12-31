module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tonnage
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ConeCost

/-!
# Hoisting

From ordinary pay/generate/detect tests to estimates on a chest with
battery, before and after entering a block.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter Topology

variable {I : Type} {M : Machine I} {s : Station I} {d : Tonnage I}
variable {p : Lamps M}

local infixl:65 " ⋒ " => moreCargo

namespace RigSkiff

section

variable (a : RigSkiff M) (E : Battery M) (i : I)

/-- Price on an equipped chest at a state. -/
def wr (P : Plate p) (Z : I → Tokens) :=
  (p i).wr (a.value i P (Z i)) (E i)

def deck (Z : I → Tokens) := (a.box i (Z i)).lash (E i)

theorem wr_deck (l : (p i).Full) (P : Plate p) (Z : I → Tokens) :
    a.wr E i P Z =
      (a.deck E i Z).carry (p i) (fun j => P.wr i (a.load i (Z i) j) (E i)) :=
  Chest.wr _ l.bright ..

variable {E} {Y : I → Tokens} (f : StepOp Y E) (P : Plate p)
  (Z Z' : I → Tokens)

def up (p : Lamps M) (f : StepOp Y E) (Z Z' : I → Tokens) :=
  a.hoisted i p f (Z i) (Z' i)

theorem signal_up :
    (a.deck E i Z).Signal (a.deck E i Z') (p i)
      (fun j => f.spin p i (a.load i (Z i) j) (a.load i (Z' i) j)) (a.up i p f Z Z') :=
  Chest.signal_send _ _ _

theorem push_deck (l : (p i).Full) :
    (a.up i p f Z Z').push (a.wr E i P Z) =
      (a.deck E i Z').carry (p i) (fun j =>
        f.push P i (a.load i (Z i) j) (a.load i (Z' i) j)) := by
  rw [a.wr_deck E i l]
  exact (a.signal_up i f Z Z').push l _

theorem pull_deck (l : (p i).Full) :
    (a.up i p f Z Z').pull (a.wr E i P Z') =
      (a.deck E i Z).carry (p i) (fun j =>
        f.pull P i (a.load i (Z i) j) (a.load i (Z' i) j)) := by
  rw [a.wr_deck E i l]
  exact (a.signal_up i f Z Z').pull l _

end

variable {a : RigSkiff M} {C Z : I → Tokens} {x w : Qty} {P Q : Plate p} {E : Battery M}
variable (h : a.Out s d C x) (n : SeaNow s C w Z)
    (k : s.Adjusted) (b : RoleSpare s.U C)
    (l : ∀ i, (p i).Full)

include h n k b l

theorem Out.ordPay {u Y} (t : SeaNow s (C ⋒ Z) u Y)
    {f : StepOp Y E} (g : OrdPay s (x+w) P Q f) {Z'} (e : Z ⋒ Y = Z') :
    d.Zero s fun i => (p i).gap
      ((a.up i p f Z Z').push (a.wr E i P Z)) (a.wr E i Q Z') := by
  subst Z'
  refine h.pay (fun i A => (p i).gap (f.push P i (A ∪ Z i) (A ∪ Z i ∪ Y i))
    (Q.wr i (A ∪ Z i ∪ Y i) (E i))) (fun _ => Lamp.gap_nonneg ..) ?_ ?_
  · intro W m q
    obtain ⟨o,z⟩ := h.manifest n k b q
    exact g _ _ o (t.fits o.toMark z)
  · intro i
    rw [a.push_deck _ _ _ _ _ (l i),a.wr_deck E i (l i), Chest.gap _ (l i)]
    simp only [load,moreCargo,total]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.union_assoc]

theorem Out.joint {r : ℕ} {u} {Y : Fin r → I → Tokens}
    (t : SeaBulk s (C ⋒ Z) u Y)
    {f : ∀ j, StepOp (Y j) E}
    (g : JointPull s (x+w) P Q f) :
    d.Zero s fun i => (p i).gap
      (Finset.univ.inf fun j =>
        (a.up i p (f j) Z (Z ⋒ Y j)).pull (a.wr E i Q (Z ⋒ Y j)))
      (a.wr E i P Z) := by
  refine h.pay (fun i A => (p i).gap
    (Finset.univ.inf fun j =>
      (f j).pull Q i (A ∪ Z i) (A ∪ Z i ∪ Y j i))
    (P.wr i (A ∪ Z i) (E i))) (fun _ => Lamp.gap_nonneg ..) ?_ ?_
  · intro W m q
    obtain ⟨o,z⟩ := h.manifest n k b q
    exact g _ _ o (t.whole.fits o.toMark z)
  · intro i
    simp_rw [a.pull_deck _ _ _ _ _ (l i)]
    rw [← Chest.finset_inf _ (l i), a.wr_deck E i (l i), Chest.gap _ (l i)]
    simp only [load,moreCargo,total,Finset.union_assoc]
    rfl

theorem Out.generate {r : ℕ} {u} {Y : Fin r → I → Tokens}
    (t : SeaBulk s (C ⋒ Z) u Y)
    {f : ∀ j, StepOp (Y j) E}
    (g : Generate s (x+w) P Q f) :
    d.Zero s fun i => (p i).gap (a.wr E i Q (Z ⋒ full Y))
      (Finset.univ.sup fun j =>
        (a.up i p (f j) (Z ⋒ partialAt Y j) (Z ⋒ full Y)).push
          (a.wr E i P (Z ⋒ partialAt Y j))) := by
  refine h.pay (fun i A => (p i).gap
    (Q.wr i (A ∪ Z i ∪ full Y i) (E i))
    (Finset.univ.sup fun j =>
      (f j).push P i (A ∪ Z i ∪ partialAt Y j i) (A ∪ Z i ∪ full Y i)))
    (fun _ => Lamp.gap_nonneg ..) ?_ ?_
  · intro W m q
    obtain ⟨o,z⟩ := h.manifest n k b q
    exact g _ _ o (t.whole.fits o.toMark z)
  · intro i
    simp_rw [a.push_deck _ _ _ _ _ (l i)]
    rw [← Chest.finset_sup _ (l i), a.wr_deck E i (l i), Chest.gap _ (l i)]
    simp only [load,moreCargo,total,Finset.union_assoc]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.union_assoc]
    rfl

end RigSkiff

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
