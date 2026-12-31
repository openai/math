module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Comparison
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fits
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.MapTensor

/-!
# Neutral registers and cabling
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith}

/-- Nonzero neutral register. -/
structure Reg (R : Arith) where
  b : R.Bundle
  alive : Alive b

abbrev Reg.Cut (A : Reg R) := A.b.Cut
lemma Reg.neutral (A : Reg R) : A.b.Neutral := A.alive.neutral
lemma Reg.pos (A : Reg R) : 0 < A.b.rank := A.alive.pos

/-- Integral isomorphism of registers. -/
structure Link (A B : Reg R) where
  iso : IsoA A.b.gen B.b.gen
  fits : A.b.Fits B.b iso

variable {A B C D : Reg R}

namespace Link

lemma ext {e f : Link A B} (h : e.iso = f.iso) : e = f := by cases e; cases f; cases h; rfl

def refl (A : Reg R) : Link A A := ⟨.refl _, .refl _⟩
def symm (e : Link A B) : Link B A := ⟨e.iso.symm, e.fits.symm⟩
def seq (e : Link A B) (f : Link B C) : Link A C := ⟨_, e.fits.trans f.fits⟩

lemma rank (e : Link A B) : A.b.rank = B.b.rank := R.rank_iso e.iso

end Link

namespace Reg
scoped infixr:78 " ≫ᵢ " => Link.seq
end Reg
open scoped Reg

variable [NeutralTensor R]

instance : One (Reg R) := ⟨⟨R.unit, NeutralTensor.unit, zero_lt_one.trans_eq R.rank_unit.symm⟩⟩


namespace Reg

@[implicit_reducible] def tensor (A B : Reg R) : Reg R :=
  ⟨A.b.tensor B.b, A.neutral.tensor B.neutral,
    (mul_pos A.pos B.pos).trans_eq (R.rank_tensor ..).symm⟩

scoped infixr:80 " ⊗ᵣ " => Reg.tensor

lemma rank_tensor (A B : Reg R) :
    (A ⊗ᵣ B).b.rank = A.b.rank * B.b.rank := R.rank_tensor ..

end Reg

namespace Link

def tensor (e : Link A B) (f : Link C D) : Link (A ⊗ᵣ C) (B ⊗ᵣ D) :=
  ⟨_, e.fits.tensor f.fits⟩

variable (A B C D)

def braid : Link (A ⊗ᵣ B) (B ⊗ᵣ A) :=
  ⟨tBraid .., ⟨_, A.b.map_tBraid_hom B.b⟩, _, A.b.map_tBraid_inv B.b⟩

def assoc : Link ((A ⊗ᵣ B) ⊗ᵣ C) (A ⊗ᵣ B ⊗ᵣ C) :=
  ⟨tAssoc .., ⟨_, A.b.map_tAssoc_hom B.b C.b⟩, _, A.b.map_tAssoc_inv B.b C.b⟩

def unitL : Link (1 ⊗ᵣ A) A :=
  ⟨tLUnit .., ⟨_, A.b.map_tLUnit_hom⟩, _, A.b.map_tLUnit_inv⟩

def unitR : Link (A ⊗ᵣ 1) A :=
  ⟨tRUnit .., ⟨_, A.b.map_tRUnit_hom⟩, _, A.b.map_tRUnit_inv⟩


end Link
namespace Reg
scoped infixr:80 " ⊗ᵢ " => Link.tensor
end Reg

namespace Link

/-- Leave the given register on the left. -/
def before (e : Link A B) (C : Reg R) : Link (C ⊗ᵣ A) (C ⊗ᵣ B) := refl C ⊗ᵢ e

def after (e : Link A B) (C : Reg R) : Link (A ⊗ᵣ C) (B ⊗ᵣ C) := e ⊗ᵢ refl C

variable (A B C D)

def swL : Link (A ⊗ᵣ B ⊗ᵣ C) (B ⊗ᵣ A ⊗ᵣ C) :=
  (assoc ..).symm ≫ᵢ (braid ..).after C ≫ᵢ assoc ..

def swR : Link ((A ⊗ᵣ B) ⊗ᵣ C) ((A ⊗ᵣ C) ⊗ᵣ B) :=
  assoc .. ≫ᵢ (braid ..).before A ≫ᵢ (assoc ..).symm

def weave : Link ((A ⊗ᵣ B) ⊗ᵣ C ⊗ᵣ D) ((A ⊗ᵣ C) ⊗ᵣ B ⊗ᵣ D) :=
  assoc .. ≫ᵢ (swL ..).before A ≫ᵢ (assoc ..).symm

end Link

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
