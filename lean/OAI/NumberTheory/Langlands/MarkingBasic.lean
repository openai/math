module

public import OAI.NumberTheory.Langlands.Base.Basic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.StateSystem
public import OAI.NumberTheory.Langlands.PrimeFact
public import OAI.NumberTheory.Langlands.TiltOfCp
public import OAI.NumberTheory.Langlands.Study
public import OAI.NumberTheory.Langlands.Jensen.Curve

/-!
# Marking a base with joint Jensen generators

Used for Paper 1 simultaneous persistence. Mark on a Study and an open
set in its region, on the arithmetic's evaluated local system on all
positive-rank register rows. The marking needn't have any compatibility
in the open set. Thus generators can require extra hypotheses globally
on that set, in applications using sufficiently small sets.

The type is simply a family of predicates, with lattice operations, so
one can test multiple markings jointly by taking suprema. Joint legality
can also be discussed one prime at a time.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

section

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

/-- A domain for applying markings. -/
structure _root_.OAI.NumberTheory.Langlands.Study.Domain (S : Study K) (U : Set (BLine K)) : Prop where
  adm : S.Admissible
  isOpen : IsOpen U
  sub : U ⊆ S.region

theorem _root_.OAI.NumberTheory.Langlands.Study.Domain.mono {S : Study K} {U V} (h : S.Domain U)
    (hV : IsOpen V) (hs : V ⊆ U) : S.Domain V :=
  ⟨h.adm, hV, hs.trans h.sub⟩

end

variable [LMS.RevalueAPI.{0}]

local notation "K(" p ")" => Tilt p (Cp p)

/-- Generators on the evaluated local systems of an arithmetic base. -/
abbrev Marking (B : Base) :=
  ∀ (p : Nat.Primes) (e : (B.prime p).Eval),
    Study K(p) → Set (BLine K(p)) → Rack.Gens e.system K(p)

namespace Marking

variable {B : Base}

def JointAt (m : Marking B) (p : Nat.Primes) : Prop :=
  ∀ (e : (B.prime p).Eval) ⦃S : Study K(p)⦄ ⦃U⦄, S.Domain U → Jensen.On e.system U (m p e S U)

def Joint (m : Marking B) : Prop := ∀ p, m.JointAt p

variable {m n : Marking B} {p : Nat.Primes}

theorem JointAt.mono' (h : m.JointAt p)
    (hs : ∀ e ⦃S : Study K(p)⦄ ⦃U⦄, S.Domain U → n p e S U ≤ m p e S U) :
    n.JointAt p := by
  intro e S U hU
  have j := h e hU
  have a := hs e hU
  exact {
    reg hx := j.reg (a _ hx)
    rank hx := j.rank (a _ hx)
    test hp _ _ hx := j.test hp (hx.subst (fun hy => .var (a _ hy))) }

theorem JointAt.mono (h : m.JointAt p) (hs : n p ≤ m p) : n.JointAt p :=
  h.mono' (fun e _ _ _ => hs e _ _)

theorem Joint.mono (h : m.Joint) (hs : n ≤ m) : n.Joint :=
  fun p => (h p).mono (hs p)

end Marking

end OAI.NumberTheory.Langlands.ArithmeticIntersections
