module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.ScRec
public import OAI.NumberTheory.Langlands.LocalWeil.LocalMap
public import OAI.NumberTheory.Langlands.Param.IndDefs
public import OAI.NumberTheory.Langlands.LocalChar.Epsilon
public import OAI.NumberTheory.Langlands.FiniteRS.PairDefs

/-!
# The finite local correspondence

Weil epsilon via induction axioms on induced character differences.
Correspondence characterized on supercuspidals by epsilon and the properties
already built into `ScRec`, and extended via the block rule.

These definitions via characterization are totalized, and shown later
to have the required properties. In particular the definition of
Weil epsilon is entirely parameter-side, not via the correspondence.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

open Langlands

open Langlands.BZ Langlands.FiniteRS

/-- Defining properties of epsilon for Weil representations for a fixed ψ,
using loc:epind (`indLine`) for all finite extensions. -/
structure IsWeilEpsilon {K : Type} [NontriviallyNormedField K] [LocalFld K]
    [IsUltrametricDist K] (ψ : AddCharacter K) (e : Param (LocalWeil K) → MerUnits) : Prop where
  add (P Q) : e (P+Q) = e P * e Q
  line (χ : LocalChar K) : e χ.toParam = χ.epsilon ψ
  indLine {L : Type} [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
    (f : ClosureHom K L) (hf : Continuous f.base) (χ : LocalChar L) {φ : AddCharacter L}
    (h : ∀ x, φ x = ψ (f.base.algebraTrace x)) :
    e (χ.toParam.ind (LocalWeil.map f hf)) /
      e (Param.ind 1 (LocalWeil.map f hf)) =
    χ.epsilon φ / (1 : LocalChar L).epsilon φ

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

/-- Weil epsilon factor (for ψ ≠ 1; normalized like Tate's). -/
@[no_expose]
def weilEpsilon (ψ : AddCharacter K) : Param (LocalWeil K) → MerUnits :=
  Classical.epsilon (IsWeilEpsilon ψ)

lemma isWeilEpsilon_of_exists {ψ : AddCharacter K} (h : ∃ e, IsWeilEpsilon ψ e) :
    IsWeilEpsilon ψ (weilEpsilon ψ) :=
  Classical.epsilon_spec h

/-- Compatibility with epsilon of pairs on unitary supercuspidals. -/
def ScRec.Good (r : ScRec K) : Prop :=
  ∀ (ψ : AddCharacter K), ψ ≠ 1 → ∀ σ τ : UPCusp K,
    weilEpsilon ψ ((r.equiv σ).toParam * (r.equiv τ).toParam) =
      pairEpsilon ψ σ.toIrr τ.toIrr

/-- The local Langlands map, in geometric Frobenius convention. -/
@[no_expose]
def localRec : Irr K → Param (LocalWeil K × SU2) :=
  Classical.epsilon fun f => ∃ r : ScRec K, r.Good ∧ f = r.extend

theorem localRec_spec (h : ∃ r : ScRec K, r.Good) :
    ∃ r : ScRec K, r.Good ∧ localRec = r.extend := by
  unfold localRec
  obtain ⟨r, hr⟩ := h
  exact Classical.epsilon_spec (p := fun f => ∃ r : ScRec K, r.Good ∧ f = r.extend)
    ⟨_, r, hr, rfl⟩

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
