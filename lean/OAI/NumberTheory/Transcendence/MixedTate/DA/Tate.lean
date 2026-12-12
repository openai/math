module

public import OAI.NumberTheory.Transcendence.MixedTate.DA.Line
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Monoidal
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.TensorCone

/-!
# Tate cells

Homological motives, so reduced Gm (`L`) is Tate(1)[1]. Also
`T` = Tate(1)[2]. Here `T` and `tateOne` are both defined by shifting
`L`, and `Tpow`, `tate` are their respective tensor powers.

Also `Cell.AllAffine`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory MonoidalCategory AlgebraicGeometry

namespace DAgm

open Cell

variable (k : Type) [Field k]

/-- Reduced Gm, the Tate cell shifted by 1. -/
@[implicit_reducible] def L : Cell (SmFT k) := pair (SmFT.torusPt (1 : kˣ))

/-- Reduced Gm shifted by 1. -/
@[implicit_reducible] def T : Cell (SmFT k) := (L k).shift 1

/-- Tate cell, weight one. -/
@[implicit_reducible] def tateOne : Cell (SmFT k) := (L k).shift (-1)

/-- Powers of T. -/
@[implicit_reducible] def Tpow : ℕ → Cell (SmFT k) :=
  Nat.rec (𝟙_ _) fun _ X => T k ⊗ X

/-- Powers of the Tate cell. -/
@[implicit_reducible] def tate : ℕ → Cell (SmFT k) :=
  Nat.rec (𝟙_ _) fun _ X => tateOne k ⊗ X

lemma L_def : L k = pair (SmFT.torusPt (1 : kˣ)) := rfl
lemma T_def : T k = (L k).shift 1 := rfl
lemma tateOne_def : tateOne k = (L k).shift (-1) := rfl

lemma Tpow_zero : Tpow k 0 = 𝟙_ _ := rfl
lemma Tpow_succ (n) : Tpow k (n+1) = T k ⊗ Tpow k n := rfl
lemma tate_zero : tate k 0 = 𝟙_ _ := rfl
lemma tate_succ (n) : tate k (n+1) = tateOne k ⊗ tate k n := rfl

def TpowOneIso : Tpow k 1 ≅ T k := ρ_ _
def tateOneIso : tate k 1 ≅ tateOne k := ρ_ _

def TIso : T k ≅ (tateOne k).shift 2 :=
  (L k).shiftAddIso' (-1) 2 1 (by decide)

def TpowIso : ∀ n : ℕ, Tpow k n ≅ (tate k n).shift (2*n)
  | 0 => (𝟙_ (Cell (SmFT k))).shiftZeroIso.symm
  | n+1 =>
    (TIso k ⊗ᵢ TpowIso n) ≪≫
    tensorShift _ _ _ 2 (2*n) ≪≫
    eqToIso (congrArg (tate k (n+1)).shift (by omega))

/-- Reduced point class. -/
def kummer {k : Type} [Field k] (u : kˣ) : 𝟙_ _ ⟶ L k :=
  singleMap (SmFT.torusPt u) ≫ inCone _

lemma kummer_def {k : Type} [Field k] (u : kˣ) :
    kummer u = singleMap (SmFT.torusPt u) ≫ inCone _ := rfl

end DAgm

variable {k : Type} [Field k]

namespace Cell

/-- All vertices affine. -/
def AllAffine (A : Cell (SmFT k)) : Prop :=
  ∀ i, IsAffine (A.X i).X

variable {A B : Cell (SmFT k)}

lemma allAffine_single (X : SmFT k) [h : IsAffine X.X] :
    (single X).AllAffine := fun _ => h

lemma AllAffine.shift (h : A.AllAffine) (n) : (A.shift n).AllAffine := h

lemma AllAffine.cone (ha : A.AllAffine) (hb : B.AllAffine) (f : A ⟶ B) :
    (Cell.cone f).AllAffine := by
  rintro (i|i)
  · exact ha i
  · exact hb i

lemma allAffine_pair {X Y : SmFT k} [IsAffine X.X] [IsAffine Y.X] (f : Y ⟶ X) :
    (pair f).AllAffine :=
  (allAffine_single Y).cone (allAffine_single X) _

lemma allAffine_unit (k : Type) [Field k] : (𝟙_ (Cell (SmFT k))).AllAffine :=
  allAffine_single (SmFT.base k)

lemma AllAffine.tensor (ha : A.AllAffine) (hb : B.AllAffine) : (A ⊗ B).AllAffine := by
  rintro ⟨i, j⟩
  have := ha i
  have := hb j
  exact inferInstanceAs (IsAffine (A.X i ⊗ B.X j).X)

lemma AllAffine.baseChange (h : A.AllAffine)
    {K : Type} [Field K] (u : Sp K ⟶ Sp k) :
    (A.map (SmFT.baseChangeFunctor u)).AllAffine := by
  intro i
  have := h i
  exact inferInstanceAs (IsAffine ((A.X i).baseChange u).X)

end Cell

namespace DAgm

open Cell
variable (k)

lemma allAffine_L : (L k).AllAffine :=
  allAffine_pair _

lemma allAffine_T : (T k).AllAffine :=
  (allAffine_L k).shift _

lemma allAffine_tateOne : (tateOne k).AllAffine :=
  (allAffine_L k).shift _

lemma allAffine_Tpow (n : ℕ) : (Tpow k n).AllAffine := by
  induction n with
  | zero => exact allAffine_unit k
  | succ n ih => exact (allAffine_T k).tensor ih

lemma allAffine_tate (n : ℕ) : (tate k n).AllAffine := by
  induction n with
  | zero => exact allAffine_unit k
  | succ n ih => exact (allAffine_tateOne k).tensor ih

end DAgm
end OAI.NumberTheory.Transcendence
