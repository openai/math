module

public import OAI.Tactic.FiniteModel.Ground.GroundingModel

/-!
# Combining runs of inputs and queries

Checked inputs establish SAT clauses in the worlds. Checked outputs
deduce queries from worlds where SAT output clauses hold. Combine via
SAT entailment. A key is an 8-bit lot index followed by the stage ix;
for fixed world, relevant keys are any whose lot index correctly names
its lot.
-/

@[expose] public section
namespace OAI.Tactic.FiniteModel.Ground
open Low

def Run (start n : Nat) (p : Nat → Prop) : Prop :=
  ∀ i, i < n → p (start+i)

theorem runEmpty (p : Nat → Prop) (start : Nat) : Run start 0 p :=
  fun _ hi => False.elim (Nat.not_lt_zero _ hi)

theorem runJoin (p : Nat → Prop) (a m n : Nat) (l : Run a m p) (r : Run (a+m) n p) :
    Run a (m+n) p := by
  intro i hi
  if h : i < m then exact l i h
  else
    rw [show a+i = a+m+(i-m) by omega]
    exact r _ (by omega)

abbrev Lots := Nat → Lot
abbrev Tag := BitVec 8

def Inputs (g : Setup) (lots : Lots) (t : SAT.Clauses) (i : Nat) : Prop :=
  ∀ (w : World g) (u : Tag), w.s.lot = lots u.toNat →
    (t.row i).Active (u ++ w.s.ix) → (t.row i).Valid t.lit w.sat

def Holds (g : Setup) (lots : Lots) (t : SAT.Clauses) : Prop :=
  ∀ (w : World g) (u : Tag), w.s.lot = lots u.toNat → SAT.Holds t (u ++ w.s.ix) w.sat

def Outputs (g : Setup) (lots : Lots) (t : SAT.Clauses) (q : Query) (r : Nat) : Prop :=
  Holds g lots t → ∀ w : World g, q.Valid w.x r

theorem conclude (g : Setup) (lots : Lots) (t t' : SAT.Clauses) (q : Query)
    (h : Run 0 t.size (Inputs g lots t))
    (h' : Run 0 q.n (Outputs g lots t' q))
    (entails : SAT.Entails t t') :
    Claim g.theory q := by
  have holds : Holds g lots t' := by
    intro w u e
    apply entails
    intro i hi
    have hn := h i hi
    rw [Nat.zero_add] at hn
    exact hn w u e
  intro s x hx r hr
  have hn := h' r hr
  rw [Nat.zero_add] at hn
  obtain ⟨pin⟩ := s.has
  exact hn holds ⟨s,x,hx,pin⟩

end OAI.Tactic.FiniteModel.Ground
