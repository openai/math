module

public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Interpolation
public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Metric
import OAI.NumberTheory.Transcendence.Schanuel.CAT.Disk

/-!
# Subsystems

Restriction to an invariant family subsets yields a wire family again.
-/

@[expose] public section
noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Circuit

open CAT

variable {R : Type*} [GateSystem R]

structure Subfamily (X : R → Type*) [Wires X] where
  carrier (A : R) : Set (X A)
  pack_mem {A B : R} {x : X A} {y : X B} :
    x ∈ carrier A → y ∈ carrier B → x ⊠ y ∈ carrier (A ◇ B)
  run_mem {A B : R} (g : A ⇝ B) {x : X A} : x ∈ carrier A → run g x ∈ carrier B
  vac_mem : vac ∈ carrier unitR

namespace Subfamily

variable {X : R → Type*} [Wires X]

def obj (F : Subfamily X) (A : R) := ↥(F.carrier A)

variable {F : Subfamily X} {A B : R}

instance : Wires F.obj where
  pack x y := ⟨x.1 ⊠ y.1, F.pack_mem x.2 y.2⟩
  run g x := ⟨run g x.1, F.run_mem g x.2⟩
  vac := ⟨vac, F.vac_mem⟩
  run_id x := Subtype.ext (run_id x.1)
  run_inv g x := Subtype.ext (run_inv g x.1)
  run_inv' g x := Subtype.ext (run_inv' g x.1)
  run_seq g h x := Subtype.ext (run_seq g h x.1)
  run_par g h x y := Subtype.ext (run_par g h x.1 y.1)
  run_swap x y := Subtype.ext (run_swap x.1 y.1)
  run_assoc x y z := Subtype.ext (run_assoc x.1 y.1 z.1)
  run_left x := Subtype.ext (run_left x.1)
  run_right x := Subtype.ext (run_right x.1)

lemma val_run (g : A ⇝ B) (x : F.obj A) : (run g x).1 = run g x.1 := rfl
lemma val_pack (x : F.obj A) (y : F.obj B) : (x ⊠ y).1 = x.1 ⊠ y.1 := rfl
lemma val_vac : (vac (X := F.obj)).1 = vac := rfl

variable [∀ A, MetricSpace (X A)]

instance : MetricSpace (F.obj A) := inferInstanceAs (MetricSpace (F.carrier A))

instance [IsometricGates X] : IsometricGates F.obj where
  dist_run g x y := dist_run g x.1 y.1
  dist_pack_right x y z := dist_pack_right x.1 y.1 z.1

instance [Nice X] : Nice F.obj where
  sq_pack x y z w := sq_pack x.1 y.1 z.1 w.1

theorem isometry_val : Isometry (fun x : F.obj A => x.1) :=
  Isometry.of_dist_eq fun _ _ => rfl

variable [∀ A, Space (X A)] [∀ A, WSpace (X A)]

class Round (F : Subfamily X) : Prop where
  closed (A : R) : IsClosed (F.carrier A)
  geo (A : R) : Geoconvex (F.carrier A)
  wet (A : R) : WClosed (F.carrier A)

variable [Round F]

instance [CompleteSpace (X A)] : CompleteSpace (F.obj A) :=
  (Round.closed A).completeSpace_coe
instance : Space (F.obj A) := (Round.geo A).space
instance : WSpace (F.obj A) := (Round.wet A).space
instance [DiskSpace (X A)] : DiskSpace (F.obj A) := (Round.wet A).disk

theorem wMap_val : WMap (fun x : F.obj A => x.1) :=
  (Round.wet A).wMap_val

def loopMap (u : C(Circle, F.obj A)) : C(Circle, X A) :=
  ⟨_, isometry_val.continuous.comp u.continuous⟩

lemma val_wCenter (u : C(Circle, F.obj A)) :
    (wCenter u).1 = wCenter (loopMap u) := rfl

instance [IsometricGates X] [PreservesInterpolation X] : PreservesInterpolation F.obj where
  wMap_run g :=
    ⟨continuous_run g, fun u v h => Subtype.ext
      ((PreservesInterpolation.wMap_run g).map (loopMap u) (loopMap v) (fun z => congrArg Subtype.val (h z)))⟩
  wMap_pack :=
    ⟨continuous_pack, fun u v w h => Subtype.ext
      (PreservesInterpolation.wMap_pack.map (loopMap u) (loopMap v) (loopMap w)
        (fun z => congrArg Subtype.val (h z)))⟩

end Subfamily
end OAI.NumberTheory.Transcendence.Schanuel.Circuit
