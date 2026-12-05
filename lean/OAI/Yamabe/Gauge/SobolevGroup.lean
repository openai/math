module

public import OAI.Yamabe.Manifolds.Bundle.SobolevSpace
public import OAI.Yamabe.Monopole.ConfigurationBundles
public import OAI.Yamabe.Manifolds.Space.Basic

namespace OAI

/-!
# The Sobolev gauge group

A gauge transformation acts trivially on the oriented frame bundle. Its action
on positive spinors is faithful and realizes the gauge group as a subspace
of the Sobolev sections of the endomorphism bundle.
-/

@[expose] public section
noncomputable section

namespace Yamabe.Gauge
open Manifolds Monopole
open Topology
open scoped Yamabe.NormedInstances

variable {X : Type} [TopologicalSpace X] [Space X]

/-- Sobolev gauge predicate on a raw field. -/
structure SobolevGauge (B : Bundle X SpinGaugeGroup) (m : ℕ) (u : X → SpinGaugeGroup) : Prop where
  rot : ∀ x, SpinGaugeGroup.rot (u x) = 1
  sob : (B.positiveSpinors.hom B.positiveSpinors).SobolevSection m (fun x => SpinGaugeGroup.pos (u x))

/-- The gauge group of a combined structure, with Sobolev regularity.

The geometric constructions require `B.Regular ⊤`, high Sobolev order, compact
base in the class supported by the global Sobolev theory. -/
structure SobolevGaugeGroup (B : Bundle X SpinGaugeGroup) (m : ℕ) where
  val : X → SpinGaugeGroup
  property : SobolevGauge B m val

namespace SobolevGaugeGroup
variable {B : Bundle X SpinGaugeGroup} {m : ℕ}

instance : CoeFun (SobolevGaugeGroup B m) (fun _ => X → SpinGaugeGroup) := ⟨val⟩

@[simp] lemma val_mk (u : X → SpinGaugeGroup) (h : SobolevGauge B m u) : (mk u h).val = u := rfl

lemma val_injective : Function.Injective (val : SobolevGaugeGroup B m → _) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ rfl
  rfl

@[ext] lemma ext {g g' : SobolevGaugeGroup B m} (h : ∀ x, g x = g' x) : g = g' :=
  val_injective (funext h)

@[simp] lemma rot (g : SobolevGaugeGroup B m) (x : X) : SpinGaugeGroup.rot (g x) = 1 := g.property.rot x

/-- The matrix on positive spinors, as a Sobolev section. -/
def matrix (g : SobolevGaugeGroup B m) :
    (B.positiveSpinors.hom B.positiveSpinors).SobolevSections m := ⟨_, g.property.sob⟩

@[simp] lemma matrix_apply (g : SobolevGaugeGroup B m) (x : X) :
    g.matrix x = SpinGaugeGroup.pos (g x) := rfl

instance : TopologicalSpace (SobolevGaugeGroup B m) :=
  .induced matrix inferInstance

lemma isInducing_matrix : IsInducing (matrix : SobolevGaugeGroup B m → _) := ⟨rfl⟩

lemma continuous_matrix : Continuous (matrix : SobolevGaugeGroup B m → _) :=
    isInducing_matrix.continuous

instance : Space (SobolevGaugeGroup B m) :=
  Space.induced _ continuous_matrix

instance : Unparameterized (SobolevGaugeGroup B m) := ⟨fun _ _ => rfl⟩

variable {T : Type*} [TopologicalSpace T] [Space T]
  {f : T → SobolevGaugeGroup B m} {n : ℕ∞} {s : Set T} {t : T}

lemma smoothWithin_iff_matrix :
    SmoothWithin n f s t ↔ SmoothWithin n (fun t => (f t).matrix) s t :=
  smoothWithin_induced_iff isInducing_matrix

lemma smoothAt_iff_matrix :
    SmoothAt n f t ↔ SmoothAt n (fun t => (f t).matrix) t :=
  smoothWithin_iff_matrix

lemma smoothOn_iff_matrix :
    SmoothOn n f s ↔ SmoothOn n (fun t => (f t).matrix) s :=
  forall_congr' fun _ => forall_congr' fun _ => smoothWithin_iff_matrix

lemma smooth_iff_matrix :
    Smooth n f ↔ Smooth n (fun t => (f t).matrix) :=
  forall_congr' fun _ => smoothAt_iff_matrix

@[jet] lemma smoothWithin_matrix (hf : SmoothWithin n f s t) : SmoothWithin n (fun t => (f t).matrix) s t :=
  smoothWithin_iff_matrix.mp hf

lemma smooth_matrix : Smooth ⊤ (matrix : SobolevGaugeGroup B m → _) :=
  smooth_iff_matrix.mp smooth_id

end SobolevGaugeGroup
end Yamabe.Gauge

end

end

end OAI
