module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Average
public import OAI.NumberTheory.Langlands.Plaque.Geo.LastGeometry
import OAI.NumberTheory.Langlands.Plaque.Geo.GeoBasic

/-!
# Globe for completed Jordan plaques

Null frontier: yes. Borel requirement: no!
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
open MGL _root_.MeasureTheory MulOpposite _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} (l : S.Scope p) (B : Type) [Fintype B] [DecidableEq B] [HaveLocale]

attribute [local instance] action jointAct

local notation "G" => l.geometry.pi B

public lemma world_sandwich : (G).Sandwich (G).completion.plaques :=
  let sw := (l.joint_ok B).completion.matches.sandwich
  { large := fun h => sw.large ⟨⟨h.measurableSet.nullMeasurableSet, h.null⟩, h.invariant, h.smooth⟩
    null := sw.null
    invariant := sw.invariant
    small := sw.small
    mass := sw.mass }

@[expose] public def world : l.Globe B :=
  Globe.ofSlotPlaques _ (l.world_sandwich B)

public lemma world_plaques : (l.world B).plaques = (G).completion.plaques := rfl

public lemma world_matches : (G).completion.Matches (l.world B).plaques :=
  (l.joint_ok B).completion.matches

public lemma large_world (s : Set (B → AutoSpace S.n F)) :
    s ∈ (l.world B).plaques.large ↔
      (G).μ (frontier s) = 0 ∧
      (∀ v, ((G).blur · v) ⁻¹' s = s) ∧
      (∀ᶠ j : B → l.J in 𝓝 1, (op j • ·) ⁻¹' s = s) :=
  ((l.world_matches B).large s).trans
    ⟨fun h => ⟨h.null, h.invariant, h.smooth⟩,
      fun h => ⟨⟨nullMeasurableSet_of_null_frontier h.1, h.1⟩, h.2.1, h.2.2⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
