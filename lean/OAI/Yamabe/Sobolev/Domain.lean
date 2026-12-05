module

public import OAI.Yamabe.Sobolev.Order
public import OAI.Yamabe.Manifolds.Model
public import OAI.Yamabe.Rn.Coordinates

namespace OAI

/-!
The spatial-domain hypotheses in the Sobolev theory: a smooth manifold (possibly
with boundary) of dimension at most four, i.e. a plain regular Manifolds model. We
include second countability, local compactness and Hausdorff.

* Explicit form: `sobModels X E` to add section variables. Like `venues`, remember
  `include E` to retain model hypotheses for lemmas mentioning only X.
* Model implicit (existential): `sobDomain X`. Sufficient for many lemmas.
* Variants: `sobModel X (Rn 4)` like `venue` (assumes model space already known).
  Or simply use `venue` / `venues` (with `variable [DimensionLEFour E]` if E generic).

Instance from explicit to implicit. In a proof use `cases domain X` to introduce
an explicit model.
-/

public section

open Yamabe.Manifolds TopologicalSpace

namespace Yamabe.Sobolev

class DimensionLEFour (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop where
  dim : Module.finrank ℝ E ≤ 4

theorem dimension_le_four (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [h : DimensionLEFour E] :
    Module.finrank ℝ E ≤ 4 := h.dim

class inductive Domain (X : Type) [outParam (TopologicalSpace X)] [outParam (Space X)] : Prop
  | intro (E : Type) [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [DimensionLEFour E]
      [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [Unparameterized X] [RegularModel X ⊤] :
      Domain X

theorem domain (X : Type) [TopologicalSpace X] [Space X] [h : Domain X] : Domain X := h

open Lean

macro "sobModels " X:ident ppSpace E:ident : command =>
  `(variable {$X $E : Type} [TopologicalSpace $X] [Space $X] [Model $X $E]
      [NormedAddCommGroup $E] [NormedSpace ℝ $E] [FiniteDimensional ℝ $E] [DimensionLEFour $E]
      [T2Space $X] [SecondCountableTopology $X] [LocallyCompactSpace $X]
      [Unparameterized $X] [RegularModel $X ⊤])

macro "sobModel " X:ident ppSpace E:term:max : command =>
  `(variable {$X : Type} [TopologicalSpace $X] [Space $X] [Model $X $E]
      [T2Space $X] [SecondCountableTopology $X] [LocallyCompactSpace $X]
      [Unparameterized $X] [RegularModel $X ⊤])

macro "sobDomain " X:ident : command =>
  `(variable {$X : Type} [TopologicalSpace $X] [Space $X] [Domain $X])

section
sobModels X E
include E
instance : Domain X := .intro E
end

/-! Dimension arithmetic for concrete models. -/

namespace DimensionLEFour

class Rank (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : outParam ℕ) : Prop where
  eq : Module.finrank ℝ E = d

instance : Rank ℝ 1 := ⟨by simp⟩
instance (n : ℕ) : Rank (Rn n) n := ⟨Rn.finrank⟩
instance (n : ℕ) : Rank (Fin n → ℝ) n := ⟨by simp⟩

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

instance [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (e f : ℕ) [he : Rank E e] [hf : Rank F f] : Rank (E × F) (e + f) :=
  ⟨by rw [Module.finrank_prod, he.eq, hf.eq]⟩

class IsSmall (n : ℕ) : Prop where
  bound : n ≤ 4

instance inst0 : IsSmall (no_index 0) := ⟨by decide⟩
instance inst1 : IsSmall (no_index 1) := ⟨by decide⟩
instance inst2 : IsSmall (no_index 2) := ⟨by decide⟩
instance inst3 : IsSmall (no_index 3) := ⟨by decide⟩
instance inst4 : IsSmall (no_index 4) := ⟨by decide⟩

instance (e : ℕ) [he : Rank E e] [h : IsSmall e] : DimensionLEFour E :=
  ⟨he.eq.trans_le h.bound⟩

end DimensionLEFour

end Yamabe.Sobolev

end

end OAI
