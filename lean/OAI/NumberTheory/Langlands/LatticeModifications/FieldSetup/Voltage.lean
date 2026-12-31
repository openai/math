module

public import OAI.NumberTheory.Langlands.LatticeModifications.Quake
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Offset
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Order

/-!
# Voltage increment through a crossing

Adopt **low** voltage conventions (`Square.offset`). On passing from
left to right the crossing square adds the offset at the leg brought
forward; at the other leg, it subtracts the offset in the swapped
square. At all other panels there is no change.

Here is only the formula (with Hilbert selection). Existence and
unambiguity in separated configurations are a separate theorem.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake

set_option autoImplicit false

open Exchange

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} (q : l.Quake)

abbrev _root_.OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.ChangeSquare (S : FieldSetup F) (p : Nat.Primes) :=
  Square S.n S.Emb (WittVector p (unitBall (Tilt p (Cp p))))

abbrev Wraps (x : q.Pair) (i j : S.Leg) (d : S.ChangeSquare p) : Prop :=
  d.Wraps (q.shape.step i) (q.shape.step j) (q.tag (.inl i)) (q.tag (.inl j))
    ((x.string false).lat (src (q.arr false) i))
    ((x.string false).lat (dst (q.arr false) i))
    ((x.string false).lat (dst (q.arr false) j))
    ((x.string true).lat (dst (q.arr true) j))

def vfig (i j : S.Leg) (d : S.ChangeSquare p) (k : S.clock.Panel) : ℝ :=
  if k = Sum.inl j then d.offset (q.shape.step i) (q.shape.step j)
    (q.tag (.inl i)) (q.tag (.inl j))
  else if k = Sum.inl i then -d.swap.offset (q.shape.step j) (q.shape.step i)
    (q.tag (.inl j)) (q.tag (.inl i))
  else 0

structure AtVoltage (x : q.Pair) (v : S.clock.Panel → ℝ) : Prop where
  ordinary : q.shape.Ordinary → v = 0
  aux (j) : v (.inr j) = 0
  flip {i j d} : q.shape.Adjacent i j → q.Wraps x i j d → v = q.vfig i j d

def vchg (x : q.Pair) : S.clock.Panel → ℝ :=
  Classical.epsilon (q.AtVoltage x)

lemma vchg_of_exists (x : q.Pair) (h : ∃ v, q.AtVoltage x v) : q.AtVoltage x (q.vchg x) :=
  Classical.epsilon_spec h

lemma vchg_of_ordinary (x : q.Pair) (h : q.shape.Ordinary) : q.vchg x = 0 := by
  refine (q.vchg_of_exists x ⟨0, fun _ => rfl, fun _ => rfl, ?_⟩).ordinary h
  intro i j d hf
  exact (Flip.no_plain (show Flip (q.arr false) (q.arr true) i j from hf) h).elim

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake
