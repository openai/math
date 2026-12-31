module
public import OAI.NumberTheory.Langlands.LatticeModifications.Windrow.Gesture
public import OAI.NumberTheory.Langlands.LatticeModifications.Tale.Era
public import OAI.NumberTheory.Langlands.LatticeModifications.Tale.Threaded

/-! # Coherent module comparison through change of arity -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Windrow
open DG Supply Pair.Illum Tale

set_option backward.isDefEq.lazyProjDelta false

def Interlocked {C D : DGCat.{0}} [Stable C] [Stable D] {A : Ac.{0}} [Tensor A]
    (e : Performance C A) (e' : Performance D A) (i : Enh C D)
    (θ : e.action.ModData e'.action (acFunctor i.h)) : Prop :=
  ∃ h : Nonempty (Promotion e), ∃ h' : Nonempty (Promotion e'),
    Backed h.some.play h'.some.play i (by
      unfold Follows
      exact h.some.action ▸ h'.some.action ▸ θ)

variable {I : Type} [Serre.Available.{0}] [Db.Law]
    {f : Starlight} {U : UFrame I} {F : Face} {c : Seal.Mode}
    {d d' : Dress f U F c} {e : Spool f U}
    {s : d.gauge.Ready} {s' : d'.gauge.Ready}
    (k : d.Shot e s)

local notation "O" => d.O
local notation "q" => d.prompt e k.bound s

structure Bundle : Prop where
  track : Nonempty (Track q)
  thin (z : Track q) : Thin z.play
  gesture (x a) : Nonempty (Gesture k.cue x a)
  go {T : Test (O).ι} {i : Link q T} (r : Roller i) :
    r.Ready → ∀ z, Pass z r k.showpiece k.cue
  native (z : Track q) :
    let l : Link q (O).fol.studio.test := (q).gauge.look
    ∃ θ : Follows (z.line (O).fol.studio.test) l.rep k.showpiece.action,
      Attested _ _ k.showpiece θ ∧
      ∀ x n, (O).fol.roll.live x n → ∀ a,
        (z.observing l θ n).move ((O).gen.obj x) a = (k.cue.mod n).move ((O).gen.obj x) a

variable {k} {k' : d'.Shot e s'} {a : d.Span d'}

def Twine (r : Dress.Salary a k k') : Prop :=
  ∃ θ, Interlocked k.showpiece k'.showpiece a.φ.rep θ ∧
    ∀ x z, θ.move ((O).gen.obj x) z = r.move.app ((O).gen.obj x) z

variable (f U F c)

/-- Ingredient for compatibility in change of arity.
The associativity test in "twine" concerns all spectators. -/
structure Ball : Prop where
  bundle {d : Dress f U F c} : d.Age → ∀ {e s} (k : d.Shot e s), Bundle k
  twine {d d' : Dress f U F c} : d.Age → d'.Age →
    ∀ {a : d.Span d'} {e s s'} {k : d.Shot e s} {k' : d'.Shot e s'} (r : Dress.Salary a k k'),
      (∀ x, ∀ z w, Tale.Cross r.move (d.O.gen.obj x) z w) → Twine r

end OAI.NumberTheory.Langlands.LatticeModifications.Windrow
