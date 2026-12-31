module

public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Lodge
public import OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Table.Bivouac
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Mosaic

/-!
# Small-world payment

We want a representative in the small world, corresponding through
a twist in the big world. Paying for an arrow means it too can be
represented, between the given representatives through the given twists.

`Endorses`: pay also for an XP pencil and its inclusions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency.Civic

open DG Emission Supply PIT Stereo Pair Illum Exchange Borealis Permafrost
open scoped Ac

set_option autoImplicit false

variable {R : Ac.{0}} [Tensor R] [Abel R] [Measured R]

variable {ι : Type} {d : ι → ℕ} {p : Panel d}

section
variable {A : Ac.{0}} [Tensor A] [Abel A] [Measured A]
variable {E : Ac.{0}}

structure Label (t : Tax R A) (F : AF A E) (a : A) where
  wire : R
  twist : IsoA (F (t wire)) (F a)

variable {t : Tax R A} {F : AF A E}

def Label.Pays {a b} (x : Label t F a) (y : Label t F b) (f : Mor a b) : Prop :=
  ∃ g : Mor x.wire y.wire, x.twist.hom ≫ₐ F.map f = F.map (t.map g) ≫ₐ y.twist.hom

def PaysEdges {v : Hall A} (m : Pair.Mosaic v p)
    (l : ∀ i, Label t F (v.wire (m.tile i))) : Prop :=
  ∀ (u : p.Test) k j i, (l (u.pt i)).Pays (l (u.pt j)) (m.printArrow u k j i)

end

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p₀ : Nat.Primes} {l : S.Scope p₀} {g : Rise l Unit}
  {I : Type} {U : UFrame I} {f : Starlight}
  [Serre.Available.{0}] [Db.Law]
  {T : Table g f U} {e : Spool f U} {π : T.Pulse}
variable (x : T.X e) (u : T.XP e π)

/-- Same eye, reset to bare. -/
def free (j : u.Eye) : x.Eye :=
  have aim : Cuisine.Aim .. := j.ok.sel
  retake j 0 ⟨aim.wide.1, aim.wide⟩

theorem slip (j : u.Eye) : Slip x u (free x u j) j :=
  ⟨rfl, rfl⟩

def Endorses {t : Tax R (f.A U)} (m : Pair.Mosaic u.hall p)
    (l : ∀ i, Label t (f.see U) (x.hall.wire (free x u (m.tile i)))) : Prop :=
  ∃ z : ∀ i, Label t (f.see U) (u.hall.wire (m.tile i)),
    (∀ i, (z i).Pays (l i) (slip x u (m.tile i)).incl) ∧ PaysEdges m z

variable (y : T.Y e) {t : Tax R (f.A U)} (β : Pair.Bank R)
  (j : y.Eye) (i : x.Eye)
  (m : Label t (f.see U) (y.hall.wire j))
  (n : Label t (f.see U) (x.hall.wire i)) (ω : Worth.Mask S)

/-- The kernel cut is right on these representatives. The order of
applying twists is Y then X; we'll use this with the twists supported
in disjoint regions. -/
def Authentic (w : Sb (m.wire ⊗ₒ n.wire)) : Prop :=
  (e.toEcho.A.map m.twist.hom n.twist.hom).push ((f.see U).sub (t.liftCut w)) =
    (f.see U).sub ((T.pair x y).ker j i ω)

/-- Kernel appointment (horizontal only). -/
def Imports : Prop :=
  ∃ w, Authentic x y j i m n ω w ∧ β w 0

end OAI.NumberTheory.Langlands.LatticeModifications.Currency.Civic
