module

public import OAI.Yamabe.MetricCollapse.CometricAlgebra
public import OAI.Yamabe.Manifolds.AtlasLocalDifferential
import OAI.Yamabe.Manifolds.ProductDifferential

/-!
Cometric fields and their induced metrics under a change of coordinates.
-/

namespace OAI

set_option maxSynthPendingDepth 8

public section

namespace Yamabe.MetricCollapse

open Manifolds Filter Topology
open scoped Yamabe.NormedInstances

variable {X Y E F : Type}
  [TopologicalSpace X] [Space X] [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace Y] [Space Y] [Model Y F] [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {f : X → Y} {x : X}

lemma isInvertible_differential [RegularModel X ⊤] [RegularModel Y ⊤]
    (hf : LocalDiffeomorphismAt ⊤ f x) : (diff f x).IsInvertible :=
  ⟨(hf.of_le le_top).diffEquiv, rfl⟩

namespace FamilyField

lemma pull_apply (f : X → Y) (s : FamilyField Y) (x : X) :
    s.pull f x = (s (f x)).pull (diff f x) := rfl

lemma metric_apply (s : FamilyField X) (N : ℕ) (x : X) :
    s.metric N x = (s x).metric N := rfl

lemma cross_apply (s : FamilyField X) (r : FamilyField Y) (p : X × Y) :
    s.cross r p = (s p.1).cross (r p.2) := rfl

lemma rescale_apply (a : X → ℝ) (s : FamilyField X) (x : X) :
    s.rescale a x = (s x).rescale (a x) := rfl

lemma freeze_apply (s : FamilyField X) (x : X) : s.freeze x = (s x).freeze := rfl

@[simp]
lemma pull_zero (f : X → Y) : pull f 0 = 0 :=
  funext fun _ => CometricFamily.pull_zero _

lemma pull_add (f : X → Y) (s r : FamilyField Y) :
    pull f (s + r) = s.pull f + r.pull f :=
  funext fun _ => CometricFamily.pull_add _ _ _

lemma pull_rescale (f : X → Y) (a : Y → ℝ) (s : FamilyField Y) :
    (s.rescale a).pull f = (s.pull f).rescale (a ∘ f) := rfl

lemma pull_freeze (f : X → Y) (s : FamilyField Y) :
    s.freeze.pull f = (s.pull f).freeze := rfl

lemma pull_eq [RegularModel X 0] (s : FamilyField Y) {g : X → Y} (he : f =ᶠ[𝓝 x] g) :
    s.pull f x = s.pull g x := by
  rw [pull_apply, pull_apply, he.self_of_nhds, diff_congr he]

lemma pull_eq_eventually [RegularModel X 0] (s : FamilyField Y) {g : X → Y} (he : f =ᶠ[𝓝 x] g) :
    s.pull f =ᶠ[𝓝 x] s.pull g :=
  he.eventually_nhds.mono fun _ => s.pull_eq

lemma pull_congr {s r : FamilyField Y} (he : s =ᶠ[𝓝 (f x)] r) (hf : ContinuousAt f x) :
    s.pull f =ᶠ[𝓝 x] r.pull f :=
  (hf.eventually he).mono fun _ h => by rw [pull_apply, pull_apply, h]

variable [RegularModel X ⊤] [RegularModel Y ⊤]

@[simp]
lemma pull_id (s : FamilyField X) : s.pull id = s := by
  funext x
  rw [pull_apply, diff_id, CometricFamily.pull_id]
  rfl

lemma push_pull (s : FamilyField Y) (hf : LocalDiffeomorphismAt ⊤ f x) :
    (s.pull f x).push (diff f x) = s (f x) :=
  CometricFamily.push_pull _ (isInvertible_differential hf)

lemma initiallyPositive_pull_iff {s : FamilyField Y} (hf : LocalDiffeomorphismAt ⊤ f x) :
    InitiallyPositive (s.pull f x) ↔ InitiallyPositive (s (f x)) :=
  InitiallyPositive.pull_iff (isInvertible_differential hf)

variable {Z G : Type}
  [TopologicalSpace Z] [Space Z] [Model Z G] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [RegularModel Z ⊤]

section Comp
variable {g : Y → Z}

lemma pull_comp (s : FamilyField Z) (hg : LocalDiffeomorphismAt ⊤ g (f x))
    (hf : LocalDiffeomorphismAt ⊤ f x) :
    s.pull (g ∘ f) x = (s.pull g).pull f x := by
  rw [pull_apply, pull_apply, pull_apply,
    diff_comp (hg.smoothAt.of_le le_top) (hf.smoothAt.of_le le_top),
    CometricFamily.pull_pull _ (isInvertible_differential hg)]
  rfl

lemma pull_comp_eventually (s : FamilyField Z) (hg : LocalDiffeomorphismAt ⊤ g (f x))
    (hf : LocalDiffeomorphismAt ⊤ f x) :
    s.pull (g ∘ f) =ᶠ[𝓝 x] (s.pull g).pull f := by
  filter_upwards [hf.continuousAt.eventually hg.eventually, hf.eventually] with _ hg hf
  exact s.pull_comp hg hf

end Comp

lemma pull_inv (s : FamilyField X) {g : Y → X} (hf : LocalInverseAt ⊤ f g x) :
    (s.pull g).pull f =ᶠ[𝓝 x] s :=
  (s.pull_comp_eventually hf.symm.localDiffeomorphismAt hf.localDiffeomorphismAt).symm.trans
    ((s.pull_eq_eventually (g := id) hf.left).trans (by rw [pull_id]))

section Cross
variable {W H : Type}
  [TopologicalSpace W] [Space W] [Model W H] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [RegularModel W ⊤]
  {g : Z → W} {z : Z}

lemma pull_cross (s : FamilyField Y) (r : FamilyField W) (hf : LocalDiffeomorphismAt ⊤ f x)
    (hg : LocalDiffeomorphismAt ⊤ g z) :
    (s.cross r).pull (Prod.map f g) (x, z) = ((s.pull f).cross (r.pull g)) (x, z) := by
  rw [pull_apply, diff_prodMap (z := (x, z)) (hf.smoothAt.of_le le_top) (hg.smoothAt.of_le le_top)]
  exact CometricFamily.pull_cross _ _ (isInvertible_differential hf) (isInvertible_differential hg)

lemma pull_cross_eventually (s : FamilyField Y) (r : FamilyField W)
    (hf : LocalDiffeomorphismAt ⊤ f x) (hg : LocalDiffeomorphismAt ⊤ g z) :
    (s.cross r).pull (Prod.map f g) =ᶠ[𝓝 (x, z)] (s.pull f).cross (r.pull g) := by
  filter_upwards [continuousAt_fst.eventually hf.eventually,
    continuousAt_snd.eventually hg.eventually] with _ hf hg
  exact pull_cross s r hf hg

end Cross

lemma metric_pull (s : FamilyField Y) (hf : LocalDiffeomorphismAt ⊤ f x) (N : ℕ) :
    (s.pull f).metric N x = (s.metric N).pull f x :=
  CometricFamily.metric_pull _ (isInvertible_differential hf) N

lemma metric_pull_eventually (s : FamilyField Y) (hf : LocalDiffeomorphismAt ⊤ f x) (N : ℕ) :
    (s.pull f).metric N =ᶠ[𝓝 x] (s.metric N).pull f :=
  hf.eventually.mono fun _ h => metric_pull s h N

end FamilyField

end Yamabe.MetricCollapse

end

end OAI
