module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Swarm
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rib

/-! # Raw tape operations (mask-free analogues of MX) -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}

namespace Tape

variable {p q r : Batch M.N}

def id (M : Machine I) (p) : Tape M p p := fun _ => Mat.id _ _ _

def seq (f : Tape M p q) (g : Tape M q r) : Tape M p r :=
  fun i => (f.val i).seq (g.val i)

def wl (r) (f : Tape M p q) : Tape M (Batch.mul r p) (Batch.mul r q) :=
  fun i => (f.val i).wl (r i)

/-- Mask-independent MX. -/
def mx (f : Tape M p q) : MX M p q := fun i _ => f.val i

def fire (f : Tape M p q) (i) : (M.bench i).Arr (M.value p i) (M.value q i) :=
  M.fire i (f.val i)

def Same (U : UFrame I) (f g : Tape M p q) := ∀ᶠ i in U.f, f.val i = g.val i

@[ext] theorem ext {f g : Tape M p q} (h : ∀ i, f.val i = g.val i) : f = g := funext h

end Tape

variable {p q : Batch M.N}

def Rib.band (d : Rib p q) : Tape M p q := fun i => (d.val i).hom _ _

def Rib.rewind (d : Rib p q) : Tape M q p := fun i => (d.val i).inv _ _

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
