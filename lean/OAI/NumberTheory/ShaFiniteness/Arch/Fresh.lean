module

public import OAI.NumberTheory.ShaFiniteness.Arch.Recipe
public import OAI.NumberTheory.ShaFiniteness.Jets.OnPort

/-!
# Unused ports
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Tape

open OAI.NumberTheory.RankCircuits NSA Pas Jets Op Stage Obj OAI.NumberTheory.HeckeWeil.AR

variable {D : Script} {S : Square D} {t : Tape S}
    {A B : NSA.Obj.{0}} {p : HP D.S A} {q : HP D.S B}
    {X Y : t.Cut}

namespace Fresh

lemma top : t.Fresh p ⊤ := fun _ _ _ _ => t.stable_top _
lemma bot : t.Fresh p ⊥ := fun _ _ _ _ => t.stable_bot _

lemma inf (h : t.Fresh p X) (k : t.Fresh p Y) : t.Fresh p (X ⊓ Y) :=
  fun _ a b c => (h a b c).inf (k a b c)

lemma sup (h : t.Fresh p X) (k : t.Fresh p Y) : t.Fresh p (X ⊔ Y) :=
  fun _ a b c => (h a b c).sup (k a b c)

lemma sub (h : t.Fresh p X) (q' : HP A B) : t.Fresh (hpSub p q') X :=
  fun _ a b c => h a b c.larger

variable [t.Register]

lemma motion (h : t.Fresh p X) (g : Gate) : t.Fresh p (t.motion g X) :=
  fun _ a b c => (h a b c).hom.map (t.act_commute a (rat_gate _) (b.commute _)).eq

variable [HIdx A]

lemma map [HIdx B] (h : t.Fresh p X) {f : D.R} (hf : f.Rat D.n)
    (hb : OnPort q f) (ho : hpOrth p q) :
    t.Fresh p ((t.act f).map X) :=
  fun _ a b c => (h a b c).hom.map (t.act_commute a hf (c.commute b hb ho)).eq

lemma split {ι : Type} [Fintype ι] (h : t.Fresh p X) (b : A ⟶ᵢ fixed ι) :
    (t.blocks (icomp b (hpGet p))).Split X :=
  (t.blocks_split ..).mpr fun _ => h (rat_block ..) (pure_block ..) (.block ..)

end Fresh

lemma basis_fresh (t : Tape S) (p : HP D.S A) :
    IsBasisLattice {X | t.Fresh p X} where
  top_mem := Fresh.top
  bot_mem := Fresh.bot
  infClosed _ h _ k := Fresh.inf h k
  supClosed _ h _ k := Fresh.sup h k

lemma Sp.fresh [t.Register] (h : t.Sp X) (p : HP D.S A) : t.Fresh p X :=
  fun _ a b _ => h.stable a b

end OAI.NumberTheory.ShaFiniteness.Tape
