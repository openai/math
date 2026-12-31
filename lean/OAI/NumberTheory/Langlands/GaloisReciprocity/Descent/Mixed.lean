module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Descent.Claim
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.FunBase

/-!
# Preservation of realization

The operations in the discussion after `lem:parity-selection` in P8.
Arbitrary real twists allowed (in particular integral weights). We spell
the operations out on multisets literally as in the manuscript: operate
on unitary factors using P6, then restore the powers of the norm.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Descent.Mixed

open GlobalLanglandsGroup

section

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  {p : ℕ} [Fact p.Prime] (ι : QpBar p ≃+* ℂ)

variable (F) in
abbrev Family := Multiset (RealFactor F)

def untwist (σ : RealFactor F) : Isobar F := Isobar.of σ.cusp.π

def retwist (I : Isobar F) (s : ℝ) : Family F :=
  I.map fun t => ⟨t.rank, Nat.pos_of_ne_zero t.ne, ⟨t.cusp, s⟩⟩

def dual (S : Family F) : Family F :=
  S.bind fun σ => retwist (untwist σ).dual (-σ.cusp.exponent)

def product (S T : Family F) : Family F :=
  S.bind fun σ => T.bind fun τ =>
    retwist ((untwist σ).box (untwist τ)) (σ.cusp.exponent + τ.cusp.exponent)

def restrictField (f : F →+* E) (S : Family F) : Family E :=
  S.bind fun σ => retwist ((untwist σ).bc f) σ.cusp.exponent

def induceField (f : F →+* E) (T : Family E) : Family F :=
  T.bind fun σ => retwist ((untwist σ).ai f) σ.cusp.exponent

def Algebraic (S : Family F) : Prop := ∀ σ ∈ S, σ.cusp.LAlg

variable [PeriodRings]

def Realizes (X : FRep (QpBar p) (AbsGal F)) (S : Family F) : Prop :=
  X.Geometric ∧ Joint ι X S

variable (F) in
structure Rules : Prop where
  add {X Y} {S T : Family F} :
    Realizes ι X S → Realizes ι Y T → Realizes ι (X.prod Y) (S + T)
  dual_op {X} {S : Family F} :
    Realizes ι X S → Realizes ι X.dual (dual S)
  dual_alg {S : Family F} :
    Algebraic S → Algebraic (dual S)
  tensor {X Y} {S T : Family F} :
    Realizes ι X S → Realizes ι Y T → Realizes ι (X.tensor Y) (product S T)
  tensor_alg {S T : Family F} :
    Algebraic S → Algebraic T → Algebraic (product S T)
  select {X} {S T : Family F} :
    Realizes ι X S → ForwardHere F ι → T ≤ S → ∃ Y, Realizes ι Y T

structure FieldRules (f : ClosureHom F E) : Prop where
  res {X S} :
    Realizes ι X S → Realizes ι (X.galRes f) (restrictField f.base S)
  res_alg {S} : Algebraic S → Algebraic (restrictField f.base S)
  ind {X T} :
    Realizes ι X T → Realizes ι (X.galInd f) (induceField f.base T)
  ind_alg {T} : Algebraic T → Algebraic (induceField f.base T)

end

def Preservation [PeriodRings] : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (ι : QpBar p ≃+* ℂ)
    (F : Type) [Field F] [NumberField F], Rules F ι ∧
      ∀ {E : Type} [Field E] [NumberField E] (f : ClosureHom F E), FieldRules ι f

end OAI.NumberTheory.Langlands.GaloisReciprocity.Descent.Mixed
