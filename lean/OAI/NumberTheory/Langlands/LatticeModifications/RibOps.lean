module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rib

/-! # Packet permutation operations -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PktPerm

open scoped Ac

variable {N : Ac.{0}} {G : Type} {p q r : Pkt N G}

def trans (d : PktPerm p q) (e : PktPerm q r) : PktPerm p r where
  reindex := d.reindex.trans e.reindex
  degree i := (d.degree i).trans (e.degree _)
  iso i := (d.iso i).trans (e.iso _)

/-- Allow specifying both indices by equality. -/
def isoAt (d : PktPerm p q) (i j) (h : d.reindex i = j) :
    IsoA (p.term i).aux (q.term j).aux :=
  h ▸ d.iso i

def symm (d : PktPerm p q) : PktPerm q p where
  reindex := d.reindex.symm
  degree j := (by rw [d.degree, d.reindex.apply_symm_apply])
  iso j := (d.isoAt _ _ (d.reindex.apply_symm_apply j)).symm

variable [Tensor N] [AddCommGroup G]

def wl (r) (d : PktPerm p q) : PktPerm (Pkt.mul r p) (r.mul q) where
  reindex := Equiv.prodCongr (.refl _) d.reindex
  degree i := congrArg (_ + ·) (d.degree i.2)
  iso i := (IsoA.refl _).tensor (d.iso i.2)

def wr (d : PktPerm p q) (r) : PktPerm (p.mul r) (q.mul r) where
  reindex := Equiv.prodCongr d.reindex (.refl _)
  degree i := congrArg (· + _) (d.degree i.1)
  iso i := (d.iso i.1).tensor (.refl _)

end OAI.NumberTheory.Langlands.LatticeModifications.PktPerm

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rib

variable {I : Type} {M : Machine I}
variable {p q r : Batch M.N}

def refl (p : Batch M.N) : Rib p p := fun _ => PktPerm.refl _

def trans (d : Rib p q) (e : Rib q r) : Rib p r :=
  fun i => (d.val i).trans (e.val i)

def symm (d : Rib p q) : Rib q p := fun i => (d.val i).symm

def wl (r) (d : Rib p q) : Rib (Batch.mul r p) (r.mul q) :=
  fun i => (d.val i).wl _

def wr (d : Rib p q) (r) : Rib (p.mul r) (q.mul r) :=
  fun i => (d.val i).wr _

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rib
