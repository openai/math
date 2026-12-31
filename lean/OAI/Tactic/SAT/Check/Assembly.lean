module

public import OAI.Tactic.SAT.Check.Step
public import OAI.Tactic.SAT.Check.Link

/-! # Composing proofs -/

@[expose] public section
namespace OAI.Tactic.SAT.Check

open SIMD

/-- A bundle proven as a consequence of the input clauses. -/
def Derived (c : Config) (input : Clauses) (b : Bundle) : Prop :=
  ∀ k M, Holds input k M → b.Claim c k M

private theorem forall_cat {w m n : Nat} (r r' : Col w) (P : BitVec w → Prop) :
    (∀ i, i < m + n → P (Col.cat m r r' i)) ↔
      (∀ i, i < m → P (r i)) ∧ (∀ i, i < n → P (r' i)) := by
  constructor
  · intro h
    exact ⟨fun i hi => by simpa [Col.cat, hi] using h i (by omega),
      fun i hi => by simpa [Col.cat, show ¬ m+i < m by omega] using h (m+i) (by omega)⟩
  · rintro ⟨h, h'⟩ i hi
    unfold Col.cat
    split
    · exact h i ‹_›
    · exact h' _ (by omega)

theorem link_cat (c : Config)
    (a : Bundle) (base ma na : Nat) (ra : Col (Codec.width Row)) (la : Col 32)
    (b : Bundle) (mb nb : Nat) (rb : Col (Codec.width Row)) (lb : Col 32)
    (ha : Linked c a base ma na ra la)
    (hb : Linked c b (base + na) mb nb rb lb) :
    Linked c (.join a b) base (ma+mb) (na+nb) (Col.cat ma ra rb) (Col.cat na la lb) := by
  intro k M f h
  have ha' := ha k M f fun i hi => by simpa [Col.cat, hi] using h i (by omega)
  have hb' := hb k M f fun i hi => by
    simpa [Col.cat, Nat.add_assoc, show ¬ na+i < na by omega] using h (na+i) (by omega)
  rw [Bundle.Claim, ← ha', ← hb']
  exact forall_cat (m := ma) (n := mb) ra rb fun v =>
    let r : Row := Codec.decode v
    r.Active k → r.Valid f M

private theorem link_iff {c : Config} {b : Bundle} {nr nl r l}
    (h : Linked c b 0 nr nl r l) (k : W) (M : Model) :
    Holds (ofColumns nr nl r l) k M ↔ b.Claim c k M := by
  rw [← h k M (Col.get nl l) (by intro i hi; simp [Col.get, hi])]
  simp only [Holds, ofColumns]
  exact forall_congr' fun i => imp_congr_right fun hi => by simp [Col.get, hi]

theorem start (c : Config) (b : Bundle) (nr nl : Nat)
    (r : Col (Codec.width Row)) (l : Col 32)
    (h : Linked c b 0 nr nl r l) :
    Derived c (ofColumns nr nl r l) b :=
  fun k M => (link_iff h k M).mp

theorem finish (c : Config) (input : Clauses) (b : Bundle) (nr nl : Nat)
    (r : Col (Codec.width Row)) (l : Col 32)
    (h : Linked c b 0 nr nl r l)
    (d : Derived c input b) :
    Entails input (ofColumns nr nl r l) :=
  fun k M p => (link_iff h k M).mpr (d k M p)

namespace Derived

variable (c : Config) (input : Clauses)

theorem step (s t : Bundle) (h : Step c s t) (d : Derived c input s) :
    Derived c input t :=
  fun k M p => h k M (d k M p)

theorem empty : Derived c input .empty :=
  fun _ _ _ => by rw [Bundle.Claim]; trivial

variable (a b : Bundle)

theorem join (ha : Derived c input a) (hb : Derived c input b) :
    Derived c input (.join a b) := by
  intro k M p
  rw [Bundle.Claim]
  exact ⟨ha k M p, hb k M p⟩

theorem left (h : Derived c input (.join a b)) :
    Derived c input a := by
  intro k M p
  have := h k M p
  rw [Bundle.Claim] at this
  exact this.1

theorem right (h : Derived c input (.join a b)) :
    Derived c input b := by
  intro k M p
  have := h k M p
  rw [Bundle.Claim] at this
  exact this.2

end Derived

end OAI.Tactic.SAT.Check
