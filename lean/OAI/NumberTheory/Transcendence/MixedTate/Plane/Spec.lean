module

public import OAI.NumberTheory.Transcendence.Groups.Velocity.Defs
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Defs
public import OAI.NumberTheory.Transcendence.Groups.RSys.Period
public import Mathlib.GroupTheory.Solvable

/-!
# Rank-two systems of elliptic type over the solvable period field
-/

@[expose] public section
noncomputable section

open Matrix

namespace OAI.NumberTheory.Transcendence.MixedTate

open Groups

/-- Systems with solvable Mumford–Tate group. -/
def SolvableSystem (p : RSys.Pred qbar HT) : RSys.Pred qbar HT :=
  fun _ _ _ X => p X ∧ Group.IsSolvable ↥(X.mt id)

/-- Field of periods on systems satisfying p with solvable Mumford–Tate group. -/
abbrev solField (p : RSys.Pred qbar HT) :=
  (SolvableSystem p).periodField

namespace Plane

variable {ι : Type}

/-- Independent family of Hodge planes. The torus parameters may be changed
simultaneously (e.g. by inversion, for weight −1). -/
structure Independent (X : ι → HSys (Fin 2)) : Prop where
  planes : ∃ u : HT → HT, Function.Surjective u ∧
    ∀ i, ∃ v : Fin 2 → ℂ, v ≠ 0 ∧
      (∀ t : HT, ((X i).T (u t)).val *ᵥ v = (t.1 : ℂ) • v) ∧
      (∀ t : HT, ((X i).T (u t)).val *ᵥ star v = (t.2 : ℂ) • star v)
  hom (i j : ι) (f : Matrix (Fin 2) (Fin 2) ℂ) : IsRationalPoint ℚ f →
    (∀ t, f * ((X i).T t).val = ((X j).T t).val * f) →
    f ≠ 0 → i = j ∧ ∃ c : ℂ, f = c • 1

class Theory : Prop where
  mt_eq {ι : Type} {X : ι → HSys (Fin 2)} :
    Independent X → ∀ i, (X i).mt id = ⊤
  generic {ι : Type} [Finite ι] {X : ι → HSys (Fin 2)} :
    Independent X →
    ∀ {p : RSys.Pred qbar HT}, p.IsGeneric → (∀ i, p (X i)) →
    ∀ (F : IntermediateField qbar ℂ), F ≤ solField p →
    ∀ (Q : ι → GL (Fin 2) ℂ),
      (∀ i, (Q i).val.det = (X i).P.val.det) →
      Q ∈ zClosureOver F {fun i => (X i).P}

end Plane

end OAI.NumberTheory.Transcendence.MixedTate
