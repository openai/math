module

public import OAI.NumberTheory.ShaFiniteness.Direct.Spec
public import OAI.NumberTheory.ShaFiniteness.Jets.OnPort
public import OAI.NumberTheory.ShaFiniteness.Flags.Basis
public import OAI.NumberTheory.ShaFiniteness.FS.BAction

/-!
# Fresh spectator ports

The analogue of `Tape.Fresh` after splitting.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits NSA Pas Jets Op Stage Obj OAI.NumberTheory.HeckeWeil.AR

variable {D : Script} {A B : NSA.Obj.{0}} {p : HP D.S A} {q : HP D.S B}

/-- Each branch component acts on a given port (may also involve gates). -/
abbrev Script.Bop.On (p : HP D.S A) (T : D.Bop) : Prop :=
  ∀ σ, OnPort p (T σ)

lemma Script.Bop.On.commute [HIdx A] [HIdx B] {T U : D.Bop}
    (h : T.On p) (k : U.On q) (hp : T.Pure) (ho : hpOrth p q) :
    Commute T U :=
  funext fun σ => ((h σ).commute (hp σ) (k σ) ho).eq

namespace BAction

variable {C : Stage} {V : C.Obj} (P : BAction D V)

def Fresh (p : HP D.S A) (X : V.Cut) : Prop :=
  ∀ ⦃T : D.Bop⦄, T.Rat → T.Pure → T.On p → (P.act T).Stable X

lemma specAction : SpecAction D.n P.vert :=
  ⟨P.vert_add, P.vert_mul, P.vert_one⟩

namespace Fresh

variable {P} {X Y : V.Cut}

lemma top : P.Fresh p ⊤ := fun _ _ _ _ => Hom.Stable.top
lemma bot : P.Fresh p ⊥ := fun _ _ _ _ => Hom.Stable.bot

lemma inf (h : P.Fresh p X) (k : P.Fresh p Y) : P.Fresh p (X ⊓ Y) :=
  fun _ a b c => (h a b c).inf (k a b c)

lemma sup (h : P.Fresh p X) (k : P.Fresh p Y) : P.Fresh p (X ⊔ Y) :=
  fun _ a b c => (h a b c).sup (k a b c)

lemma sub (h : P.Fresh p X) (q' : HP A B) : P.Fresh (hpSub p q') X :=
  fun _ a b c => h a b fun σ => (c σ).larger

lemma vert (h : P.Fresh p X) {T : D.R} (ht : T.Rat D.n) (hp : T.Pure)
    (ho : OnPort p T) : (P.vert T).Stable X :=
  h (D.rat_lift ht) (fun _ => hp) (fun _ => ho)

variable [HIdx A]

lemma map [HIdx B] (h : P.Fresh p X) {T : D.Bop} (ht : T.Rat)
    (hp : T.On q) (ho : hpOrth p q) : P.Fresh p ((P.act T).map X) :=
  fun _ a b c => (h a b c).map (P.act_commute a ht (c.commute hp b ho)).eq

lemma comap [HIdx B] (h : P.Fresh p X) {T : D.Bop} (ht : T.Rat)
    (hp : T.On q) (ho : hpOrth p q) : P.Fresh p ((P.act T).comap X) :=
  fun _ a b c => (h a b c).comap (P.act_commute a ht (c.commute hp b ho)).eq

lemma split [C.Full] {ι : Type} [Fintype ι] (h : P.Fresh p X) (b : A ⟶ᵢ fixed ι) :
    (P.specAction.blocks (icomp b (hpGet p))).Split X :=
  (P.specAction.blocks_split ..).mpr fun _ => h.vert (rat_block ..) (pure_block ..) (.block ..)

end Fresh

lemma basis_fresh [C.Full] (p : HP D.S A) : IsBasisLattice {X | P.Fresh p X} where
  top_mem := Fresh.top
  bot_mem := Fresh.bot
  infClosed _ h _ k := Fresh.inf h k
  supClosed _ h _ k := Fresh.sup h k

end BAction
end OAI.NumberTheory.ShaFiniteness
