module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.SpreadGeneration
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Cov

/-!
# Flag generation

*Arithmetic estimates* §8 (L19558–94).
Connections, generated filtrations, closure under some operations;
equality between generated and transverse (Theorem 8.8);
and the forced jets formula.

Either convention for arc seeds (see `liberal` on `Slot.GenL`).
Use `Compass` for coordinate derivatives.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags

open Matrix
open scoped PowerSeries LaurentSeries

section

variable (liberal : Bool) {K : IntermediateField ℚ ℂ} {n : Type} [DecidableEq n] [Fintype n]

/-- Subspace of outputs at the center forced by a single input. -/
def forced (X : Slot 2 K n) (i : ℤ) (m : ℕ) (v : n → K) :
    Submodule K (n → K) :=
  ⨅ F : ModuleFlag K n, ⨅ (_ : X.GenK liberal F), ⨅ (_ : v ∈ F i), F (i-m)

end

/-- The generation theorem and the forced jets formula. -/
class Generation : Prop where
  center (liberal : Bool) {K : IntermediateField ℚ ℂ} [IsAlgClosed K]
      (C : Coords K) {n : Type} [DecidableEq n] [Fintype n] (X : Slot 2 K n)
      (F : ModuleFlag K n) :
    X.GenK liberal F ↔ F.Good ∧ ∀ i, F.Griff (C.dir X.matrix i)
  all_dirs (liberal : Bool) {K : IntermediateField ℚ ℂ} [IsAlgClosed K]
      {n : Type} [DecidableEq n] [Fintype n] (X : Slot 2 K n) (F : ModuleFlag K n) :
    X.GenK liberal F ↔ F.Good ∧ ∀ D, F.Griff (covK X.matrix D)
  jets (liberal : Bool) {K : IntermediateField ℚ ℂ} [IsAlgClosed K]
      (C : Coords K) {n : Type} [DecidableEq n] [Fintype n] (X : Slot 2 K n)
      (i : ℤ) (m : ℕ) (v : n → K) :
    forced liberal X i m v = C.jets X.matrix m v

/-- Generation implies transversality. And transversality itself passes to
subquotients and across specialization as in L19558–61. In fact each
direction separately, allowing arbitrary base derivations. -/
structure TransverseLaws (liberal : Bool) (K : IntermediateField ℚ ℂ) : Prop where
  lattice {n : Type} [DecidableEq n] [Fintype n] (X : Slot 2 K n) (d v) :
    covL X.matrix d (latticeCoord v) = latticeCoord (covA X.matrix d v)
  scaled {n : Type} [DecidableEq n] [Fintype n] (X : Slot 2 K n) (D v) :
    covA X.matrix (some D) ((PowerSeries.X : K⟦X⟧) • v) =
      (PowerSeries.X : K⟦X⟧) • covA X.matrix (some D) v
  reduce_vector {n : Type} [DecidableEq n] [Fintype n] (X : Slot 2 K n) (D v) :
    covK X.matrix D (centerCoord v) = centerCoord (covA X.matrix (some D) v)
  reduce {n : Type} [DecidableEq n] [Fintype n] (X : Slot 2 K n)
      (D) (F : ModuleFlag K⸨X⸩ n) :
    F.Griff (covL X.matrix (some D)) → F.sp.Griff (covK X.matrix D)
  passL {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
      {X : Slot 2 K m} {Y : Slot 2 K n} {M} (_h : X.Map Y M) (d) :
    (∀ v, covL Y.matrix d ((castL M) *ᵥ v) = (castL M) *ᵥ covL X.matrix d v) ∧
      (∀ F : ModuleFlag K⸨X⸩ m, F.Griff (covL X.matrix d) →
        (F.map (castL M)).Griff (covL Y.matrix d)) ∧
      (∀ G : ModuleFlag K⸨X⸩ n, G.Griff (covL Y.matrix d) →
        (G.comap (castL M)).Griff (covL X.matrix d))
  generatedL {n : Type} [DecidableEq n] [Fintype n] {X : Slot 2 K n}
      {F : ModuleFlag K⸨X⸩ n} :
    X.GenL liberal F → F.Good ∧ ∀ d, F.Griff (covL X.matrix d)
  passK {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
      {X : Slot 2 K m} {Y : Slot 2 K n} {M} (_h : X.Map Y M) (d) :
    (∀ v, covK Y.matrix d (M *ᵥ v) = M *ᵥ covK X.matrix d v) ∧
      (∀ F : ModuleFlag K m, F.Griff (covK X.matrix d) →
        (F.map M).Griff (covK Y.matrix d)) ∧
      (∀ G : ModuleFlag K n, G.Griff (covK Y.matrix d) →
        (G.comap M).Griff (covK X.matrix d))
  generatedK {n : Type} [DecidableEq n] [Fintype n] {X : Slot 2 K n}
      {F : ModuleFlag K n} :
    X.GenK liberal F → F.Good ∧ ∀ d, F.Griff (covK X.matrix d)

/-- Generation preserved by stepwise intersection and sum, realized by
diagonal inclusion and addition respectively. -/
def Meets (liberal : Bool) {K : IntermediateField ℚ ℂ}
    {n : Type} [DecidableEq n] [Fintype n] (X : Slot 2 K n) : Prop :=
  (∃ S, X.IsSum X S) ∧ ∀ S, X.IsSum X S →
    let i : Matrix (n ⊕ n) n K := fromRows 1 1
    let p : Matrix n (n ⊕ n) K := fromCols 1 1
    X.Map S i ∧ (∀ v, i *ᵥ v = Sum.elim v v) ∧
    S.Map X p ∧ (∀ v w, p *ᵥ Sum.elim v w = v + w) ∧
    Function.Injective i.mulVec ∧ Function.Surjective p.mulVec ∧
    (∀ F G : ModuleFlag K⸨X⸩ n, X.GenL liberal F → X.GenL liberal G →
      S.GenL liberal (F.plus G) ∧
      (F.plus G).comap (castL i) = F ⊓ G ∧ X.GenL liberal (F ⊓ G) ∧
      (F.plus G).map (castL p) = F ⊔ G ∧ X.GenL liberal (F ⊔ G)) ∧
    (∀ F G : ModuleFlag K n, X.GenK liberal F → X.GenK liberal G →
      S.GenK liberal (F.plus G) ∧
      (F.plus G).comap i = F ⊓ G ∧ X.GenK liberal (F ⊓ G) ∧
      (F.plus G).map p = F ⊔ G ∧ X.GenK liberal (F ⊔ G))

/-- Transversality and operational closure (L19558–61, L19586–94). -/
class Laws : Prop where
  transversality (liberal : Bool) (K : IntermediateField ℚ ℂ) [IsAlgClosed K] :
    TransverseLaws liberal K
  meets (liberal : Bool) {K : IntermediateField ℚ ℂ} [IsAlgClosed K]
      {n : Type} [DecidableEq n] [Fintype n] (X : Slot 2 K n) :
    Meets liberal X
  tensor (liberal : Bool) {K : IntermediateField ℚ ℂ} [IsAlgClosed K]
      {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
      (X : Slot 2 K m) (Y : Slot 2 K n) :
    (∃ Z, X.IsTensor Y Z) ∧ ∀ Z, X.IsTensor Y Z →
      ∀ F G, X.GenL liberal F → Y.GenL liberal G → Z.GenL liberal (F.tensor G)

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags
