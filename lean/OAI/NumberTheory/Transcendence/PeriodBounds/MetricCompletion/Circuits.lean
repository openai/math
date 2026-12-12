module

public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Interpolation
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Disk
import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Tactic

/-!
# Supplement to circuit vocabulary

These lemmas just make explicit coherence identities
handled by the PeriodRelations circuit tactic, and the analogue of
PeriodRelations CAT.Disk WMap.fill_map (adapted proof) on products.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ReplicaWires

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT

variable {R : Type*} [GateSystem R]
variable {A B C D E F : R}

section
variable [Coherent R]

lemma swap (g : A ⇝ B) (h : C ⇝ D) :
    g ⨷ h ⨟ swapG = swapG ⨟ h ⨷ g := by circuit

lemma assoc (g : A ⇝ B) (h : C ⇝ D) (i : E ⇝ F) :
    (g ⨷ h) ⨷ i ⨟ assocG = assocG ⨟ g ⨷ h ⨷ i := by circuit

lemma left (g : A ⇝ B) :
    idG ⨷ g ⨟ leftG = leftG ⨟ g := by circuit

lemma right (g : A ⇝ B) :
    g ⨷ idG ⨟ rightG = rightG ⨟ g := by circuit

end

variable {X : R → Type*} [Wires X] [∀ A, MetricSpace (X A)]
    [∀ A, WSpace (X A)] [PreservesInterpolation X]

lemma fill_pair (u : C(Circle, X A)) (v : C(Circle, X B)) :
    ∃ w : C(Circle, X (A ◇ B)),
      (∀ z, u z ⊠ v z = w z) ∧
      ∀ z ∈ Metric.closedBall (0 : ℂ) 1, fill u z ⊠ fill v z = fill w z := by
  let w : C(Circle, X (A ◇ B)) :=
    ⟨fun z => u z ⊠ v z, PreservesInterpolation.wMap_pack.continuous.comp (u.continuous.prodMk v.continuous)⟩
  refine ⟨w, fun _ => rfl, fun z hz => ?_⟩
  rcases disk_cases hz with h|⟨p,rfl⟩
  · rw [fill_eq h, fill_eq h, fill_eq h]
    exact PreservesInterpolation.wMap_pack.map _ _ _ (fun _ => rfl)
  · rw [fill_circle, fill_circle, fill_circle]
    rfl

end OAI.NumberTheory.Transcendence.PeriodBounds.ReplicaWires
