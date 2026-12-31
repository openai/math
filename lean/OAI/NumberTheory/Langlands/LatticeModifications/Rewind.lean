module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SceneRetake
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Abacus
public import OAI.NumberTheory.Langlands.LatticeModifications.Clone

/-! # Reindexing a ruler and a stamp -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications

open PIT

variable {I J D T : Type} {M : Machine I} [CategoryTheory.SmallCategory T]

@[instance_reducible] def PIT.Entry.retake (e : Entry I D) (p : J → I) : Entry J D :=
  ⟨e.width, fun j => e.year (p j), e.yaw⟩

@[instance_reducible] def PIT.Batch.retake {N : I → Ac.{0}} (a : Batch N) (p : J → I) :
    Batch (fun j => N (p j)) :=
  fun j => a (p j)

def PIT.MX.retake {a b} (f : MX M a b) (p : J → I) :
    MX (M.retake p) (a.retake p) (b.retake p) :=
  fun j => f (p j)

@[instance_reducible] def Emission.Reel.retake (r : Reel M T) (p : J → I) :
    Reel (M.retake p) T where
  packet t := (r.packet t).retake p
  map f := (r.map f).retake p

namespace PIT

@[instance_reducible] def Ruler.retake (r : Ruler M D T) (p : J → I) :
    Ruler (M.retake p) D T where
  reel := r.reel.retake p
  tag t := (r.tag t).retake p

@[instance_reducible] def Stamp.retake (s : Stamp M) (p : J → I) :
    Stamp (M.retake p) where
  mark j := s.mark (p j)
  aux j := s.aux (p j)

@[instance_reducible] def Abacus.retake (a : Abacus M D T) (p : J → I) :
    Abacus (M.retake p) D T :=
  ⟨a.stamp.retake p, a.ruler.retake p⟩

variable {R : M.Revision}
open Filter

def MX.Agrees (U : UFrame I) {a b} (f : MX M a b) (g : MX (M.revise R) a b) : Prop :=
  ∀ᶠ i in U.f, ∀ j, (f.val i j).Twin (g.val i j)

def MX.retype {a b c d} (f : MX M a b) (p : a = c) (q : b = d) : MX M c d :=
  p ▸ q ▸ f

end PIT

open _root_.CategoryTheory
variable {R : M.Revision}

structure Emission.Reel.Twin (U : UFrame I) (r : Reel M T) (t : Reel (M.revise R) T) : Prop where
  packet (a) : r.packet a = t.packet a
  agrees {a b} (f : a ⟶ b) :
    MX.Agrees U (r.map f) ((t.map f).retype (packet _).symm (packet _).symm)

structure PIT.Ruler.Twin (U : UFrame I) (r : Ruler M D T) (t : Ruler (M.revise R) D T) : Prop
    extends Emission.Reel.Twin U r.reel t.reel where
  tag (a) : r.tag a = t.tag a

end OAI.NumberTheory.Langlands.LatticeModifications
