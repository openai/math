module

public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Center
public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Interpolation
import OAI.NumberTheory.Transcendence.Schanuel.CAT.Disk

/-!
# Centering respects W

A pointwise balanced displacement between loops induces a balanced
displacement of centers. Indeed apply submean to parallel powers.
Thus `CoreState` inherits the disk structures.
-/

@[expose] public noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Circuit

open CAT MeasureTheory

variable {R : Type*} [GateSystem R] {X : R → Type*}
variable [Wires X] [∀ A, MetricSpace (X A)] [IsometricGates X]
variable [∀ A, WSpace (X A)] [PreservesInterpolation X] {A : R}

theorem wMap_amp (n : ℕ) : WMap (fun x : X A => amp x n) := by
  induction n with
  | zero =>
    change WMap (fun x : X A => x)
    exact ⟨continuous_id, fun _ _ h => congrArg _ (ContinuousMap.ext h)⟩
  | succ n ih =>
    have hw : WMap (fun y : X (ampR A n) => y ⊠ y) := {
      continuous := continuous_pack.comp (continuous_id.prodMk continuous_id)
      map := fun u v h => PreservesInterpolation.wMap_pack.map u u v h
    }
    exact hw.comp ih

variable [∀ A, Space (X A)]

theorem balanced_wCenter (u v : C(Circle, X A))
    (h : ∀ z, Balanced (u z) (v z)) : Balanced (wCenter u) (wCenter v) := by
  apply Balanced.of_bound (∫ z, dist (u z) (v z) ∂circleMeasure)
  intro n
  let tr (p : C(Circle, X A)) : C(Circle, X (ampR A n)) :=
    ⟨fun z => amp (p z) n, (wMap_amp n).continuous.comp p.continuous⟩
  have he (p : C(Circle, X A)) : amp (wCenter p) n = wCenter (tr p) :=
    (wMap_amp n).map _ _ (fun _ => rfl)
  rw [he, he]
  refine (dist_wCenter_le ..).trans_eq ?_
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => (h z).dist_amp n)

variable [Anchor X]

namespace CoreState

omit [IsometricGates X] [∀ A, WSpace (X A)] [PreservesInterpolation X] [∀ A, Space (X A)] in
def loopVal (u : C(Circle, CoreState X A)) : C(Circle, X A) :=
  ⟨fun z => (u z).val, continuous_val.comp u.continuous⟩

instance : WSpace (CoreState X A) where
  wCenter u := ⟨wCenter (loopVal u), by
    rw [← wCenter_const (basePt A)]
    exact balanced_wCenter _ _ (fun z => (u z).balanced)⟩
  wCenter_const x := val_injective (wCenter_const x.val)
  dist_wCenter_le u v := dist_wCenter_le (loopVal u) (loopVal v)

theorem wMap_val : WMap (val : CoreState X A → X A) where
  continuous := continuous_val
  map u v h := congrArg wCenter (show loopVal u = v from ContinuousMap.ext h)

instance [DiskSpace (X A)] : DiskSpace (CoreState X A) :=
  wMap_val.disk val_injective

instance : PreservesInterpolation (CoreState X) where
  wMap_run g := {
    continuous := continuous_run _
    map := fun u v h => val_injective <|
      (PreservesInterpolation.wMap_run g).map (loopVal u) (loopVal v) (fun z => congrArg val (h z))
  }
  wMap_pack := {
    continuous := continuous_pack
    map := fun u v w h => val_injective <|
      PreservesInterpolation.wMap_pack.map (loopVal u) (loopVal v) (loopVal w)
        (fun z => congrArg val (h z))
  }

end CoreState

end OAI.NumberTheory.Transcendence.Schanuel.Circuit
