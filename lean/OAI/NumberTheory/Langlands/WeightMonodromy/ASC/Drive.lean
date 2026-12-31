module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Age

/-!
# Layer tables for ignition
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC

open GaloisReciprocity

variable {K : Sky} {S : Static} {F : Surface K S}
variable {X : Shape K} {A : Alphabet}

/-- A table cut assembled piecewise by layers with specified property. -/
def Layers (P : S.Flag A → Prop) (D : (F.slot X).Cut A) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (Y : ι → Shape K) (p : X.Partition Y)
      (d : ι → S.Flag A), ∀ i,
    (Y i).Regular ∧ (d i).InRange 0 1 ∧ P (d i) ∧
    (F.res (p.mask i)).cut D = F.layer (Y i) (d i)

/-- Ignition drive, in ν ranking. The drive cut occupies a layer in
each of finitely many pieces (formed by partitioning on location). -/
structure Drive (D : (F.slot X).Cut A) : Prop where
  regular : X.Regular
  short : X.Short
  high : X.side = .high
  layers : Layers (fun _ => True) D

/-- Specification of increasing layer depths by a scalar. -/
def Deeper (D E : (F.slot X).Cut A) : Prop :=
  ∃ (δ : ℝ) (_ : 0 ≤ δ) (ι : Type) (_ : Fintype ι) (Y : ι → Shape K)
      (p : X.Partition Y) (d : ι → S.Flag A), ∀ i,
    (Y i).Regular ∧ (d i).InRange 0 (1 - δ) ∧
    (F.res (p.mask i)).cut D = F.layer (Y i) (d i) ∧
    (F.res (p.mask i)).cut E = F.layer (Y i) ((d i).addConst δ)

variable {Y Z : Shape K}

/-- Extending the slot by another location piece. -/
def Extend (D : (F.slot X).Cut A) (E : (F.slot Y).Cut A)
    (D' : (F.slot Z).Cut A) : Prop :=
  ∃ (p : X.Mask Z) (q : Y.Mask Z), X.Apart Y ∧
    (∀ᵐ z ∂K.κ, Z.thick z = X.thick z + Y.thick z) ∧
    (F.res p).cut D' = D ∧ (F.res q).cut D' = E

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC
