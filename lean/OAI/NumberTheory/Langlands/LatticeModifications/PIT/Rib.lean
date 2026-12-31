module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Machine
public import OAI.NumberTheory.Langlands.LatticeModifications.PktPerm

/-!
# Structural matrices

Lifting passive structural permutations year-by-year.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

variable {I : Type} {M : Machine I}

/-- Packet permutation in each year. -/
def Rib {N : I → Ac.{0}} (p q : Batch N) :=
  ∀ i, PktPerm (p i) (q i)

namespace Rib

variable {p q : Batch M.N}

def val (d : Rib p q) (i) : PktPerm (p i) (q i) := d i

def hom (d : Rib p q) : MX M p q :=
  fun i _ => (d.val i).hom _ _

def inv (d : Rib p q) : MX M q p :=
  fun i _ => (d.val i).inv _ _

def assoc (p q r : Batch M.N) : Rib ((p.mul q).mul r) (p.mul (q.mul r)) :=
  fun _ => PktPerm.assoc ..

def braid (p q : Batch M.N) : Rib (p.mul q) (q.mul p) :=
  fun _ => PktPerm.braid ..

def left (p : Batch M.N) : Rib ((Batch.unit _).mul p) p :=
  fun _ => PktPerm.left _

def right (p : Batch M.N) : Rib (p.mul (Batch.unit _)) p :=
  fun _ => PktPerm.right _

end Rib

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
