module

public import OAI.Yamabe.Elliptic.SobolevOperatorDef
public import OAI.Yamabe.Sobolev.Domain
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import OAI.Yamabe.Elliptic.FirstOrderFamily
import OAI.Yamabe.Manifolds.Bundle.SobolevEmbedding
import OAI.Yamabe.Sobolev.MixedDerivatives
import OAI.Yamabe.Manifolds.Bundle.SobolevFamilies
import OAI.Yamabe.Manifolds.SmoothWithin.PartialDerivative
import OAI.Yamabe.Manifolds.Bundle.Tensors
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Topology.Instances.RealVectorSpace

namespace OAI

/-!
# Sobolev theory of a differential operator

For mixed regularity, use the local expression (`leibniz_clm`) in a frame.
Spatial differentiation has cost one derivative; all other operations
preserve mixed regularity, since the operator coefficients are smooth.

This implies the desired global statements (on compact base) quite easily.
We use the bridge between Mix and smooth families with values in H.

If zero symbol, compactness follows by factoring as an order zero operator
followed by a compact inclusion.
-/

set_option maxSynthPendingDepth 8

namespace Yamabe.Elliptic.SobolevRealization

open Manifolds Sobolev
open Filter Set
open scoped Topology NormedInstances

sobModels X E

variable {V W : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

variable {P : VectorBundle X V} {Q : VectorBundle X W} {m : ℕ} [HighOrder m]

theorem one_low (m : ℕ) [HighOrder m] : (1 : ℕ∞) + 4 ≤ m := by
  exact_mod_cast (show 1 + 4 ≤ m from le_trans (by decide) (high_order m))

section
variable {T : Type} [TopologicalSpace T] [Space T]
variable {s : Set T}
variable {D : T → (X → V) → X → W} {σ : T → X → (E →L[ℝ] ℝ) → V → W}

public theorem mix (h : FirstOrderFamilyOn P Q D σ s)
    (hP : P.Regular ⊤) (_hQ : Q.Regular ⊤)
    {n : ℕ∞} {t : T} (ht : t ∈ s) {x : X} {u : T → X → V}
    (hu : P.MixedSectionWithin n (m+1) u s t x) :
    Q.MixedSectionWithin n m (fun p => D p (u p)) s t x := by
  let e (y : X) := (P.frame x y).toContinuousLinearMap
  let w (p : T) (y : X) := (P.frame x y).symm (u p y)
  have he : ((1 : VectorBundle X V).hom P).SmoothSectionAt ⊤ e x :=
    Bundle.smoothFrameAt_frame.smoothBundleMapAt.smoothSectionAt
  have hw : MixedRegularityWithin n (m+1) w s t x := hu
  have hdw : ((tangentBundle X).hom P).MixedSectionWithin n m (fun p y => e y ∘L diff (w p) y) s t x := by
    -- Frame on Hom(T,P) cancels the P-frame e.
    have hd := hw.dx
    unfold Bundle.MixedSectionWithin at hd ⊢
    apply hd.congr
    filter_upwards with z
    ext v
    rw [Bundle.frame_hom_symm_apply, Bundle.frame_hom_symm_apply]
    exact (P.frame x z.2).symm_apply_apply _
  have hB : ((1 : VectorBundle X V).hom Q).MixedSectionWithin n m (fun p => opMap (D p) e) s t x := by
    apply Bundle.MixedSectionWithin.of_joint
    rw [insert_eq_of_mem ht, ← Bundle.hom_pull, Bundle.pull_one]
    exact (h.opMap_smooth_fixed hP ht he).of_le le_top
  have hA : (((tangentBundle X).hom P).hom Q).MixedSectionWithin n m (fun p y => symbolLift (σ p y)) s t x := by
    apply Bundle.MixedSectionWithin.of_joint
    rw [insert_eq_of_mem ht, ← Bundle.hom_pull, ← Bundle.hom_pull]
    exact (h.symbolLift_smooth hP (t,x) ⟨ht, mem_univ _⟩).of_le le_top
  have hw' : (1 : VectorBundle X V).MixedSectionWithin n m w s t x :=
    hw.lower (Nat.le_succ _)
  apply ((hB.clm_apply hw').add (hA.clm_apply hdw)).congr
  have hw_ev := hw.eventually
  rw [insert_eq_of_mem ht] at hw_ev ⊢
  have hsnd : Tendsto Prod.snd (𝓝[s ×ˢ univ] (t,x)) (𝓝 x) :=
    continuous_snd.continuousWithinAt
  filter_upwards [self_mem_nhdsWithin, hw_ev,
    hsnd.eventually (he.eventually (Bundle.regular_one.hom hP _))] with ⟨p,y⟩ hz hwy hey
  have hy : SmoothAt 1 (w p) y := hwy.right (show 1 + 3 ≤ m+1 from le_trans (by decide) (high_order (m+1)))
  have eq : u p = (fun b => e b (w p b)) :=
    funext fun b => ((P.frame x b).apply_symm_apply _).symm
  rw [eq]
  exact (h.op hz.1).leibniz_clm (hey.of_le le_top) hy

variable [CompactSpace X]

/-- On a family, unrestricted parameter set. -/
private theorem sm_action (h : FirstOrderFamily P Q D σ)
    (hP : P.Regular ⊤) (hQ : Q.Regular ⊤)
    {u : T → P.SobolevSections (m+1)} (hu : Smooth ⊤ u) :
    Smooth ⊤ (fun t => Q.toSobolev m (D t (u t))) := by
  intro t
  exact ((Bundle.mixedSection_iff hQ).mp
    (fun x => mix h hP hQ (mem_univ t) ((Bundle.smoothAt_iff_mixedSection hP).mp (hu t) x))).2

public theorem smooth
    (h : FirstOrderFamilyOn P Q D σ s) (hP : P.Regular ⊤) (hQ : Q.Regular ⊤) :
    SmoothOn ⊤ (fun t => sobolevOperator m P Q (D t)) s := by
  -- Apply the previous lemma on the space s × H, then differentiate on H.
  let a (z : s × P.SobolevSections (m+1)) := z.1.val
  have h' : FirstOrderFamily P Q (D ∘ a) (σ ∘ a) :=
    h.compose (smooth_subtype_val.comp smooth_fst).smoothOn (fun z _ => z.1.property)
  let f (z : s × P.SobolevSections (m+1)) := Q.toSobolev m (D (a z) z.2)
  have hf : Smooth ⊤ f := sm_action h' hP hQ smooth_snd
  simp_rw [sobolevOperator_def]
  apply smooth_restrict_iff.mp
  intro t
  exact ((hf (t,0)).fderiv_right (m := ⊤) le_top).comp (f := fun y => (y, 0))
    (smoothAt_id.prodMk smoothAt_const)

end

variable [CompactSpace X]
variable {D : (X → V) → X → W} {σ : X → (E →L[ℝ] ℝ) → V → W}

public theorem sobolev (h : FirstOrder P Q D σ) (hP : P.Regular ⊤) (hQ : Q.Regular ⊤)
    {u : X → V} (hu : P.SobolevSection (m+1) u) :
    Q.SobolevSection m (D u) := by
  rw [Bundle.sob_iff hP] at hu
  rw [Bundle.sob_iff hQ]
  exact fun x => mix h.family hP hQ (mem_univ _) (hu x)

public theorem apply (h : FirstOrder P Q D σ) (hP : P.Regular ⊤) (hQ : Q.Regular ⊤)
    (u : P.SobolevSections (m+1)) (x : X) :
    sobolevOperator m P Q D u x = D u x := by
  let f (u : P.SobolevSections (m+1)) := Q.toSobolev m (D u)
  have val (u : P.SobolevSections (m+1)) : (f u).val = D u := Bundle.val_toSobolev (sobolev h hP hQ u.property)
  have add : ∀ u v, f (u+v) = f u + f v := by
    intro u v
    apply HilbertSections.val_injective
    rw [val, HilbertSections.val_add u v, HilbertSections.val_add, val, val]
    funext y
    exact h.add (Bundle.SobolevSection.smoothSection u.property hP (one_low _) y)
      (Bundle.SobolevSection.smoothSection v.property hP (one_low _) y)
  have cont : Continuous f := (sm_action h.family hP hQ smooth_id).continuous
  let L := (AddMonoidHom.mk' f add).toRealLinearMap cont
  rw [sobolevOperator_def]
  change (fderiv ℝ L 0) u x = _
  rw [L.fderiv]
  exact congrFun (val u) x

public theorem compact (h : FirstOrder P Q D σ) (hP : P.Regular ⊤) (hQ : Q.Regular ⊤)
    (hσ : σ = 0) :
    IsCompactOperator (sobolevOperator m P Q D) := by
  let M := pointMap P D
  let G := P.mapSobolev Q (m+1) M
  have hM : (P.hom Q).SobolevSection (m+1) M :=
    (h.pointMap_smooth hP hσ).sob (hP.hom hQ)
  have eq : ⇑(sobolevOperator m P Q D) = Q.lower (m+1) m ∘ G := by
    funext u
    apply HilbertSections.ext
    intro x
    dsimp only [G]
    rw [Function.comp_apply, apply h hP hQ, Bundle.lower_apply hQ (Nat.le_succ _),
      Bundle.mapSobolev_apply hP hQ hM]
    exact (h.pointMap_apply (congrFun hσ x) (Bundle.SobolevSection.smoothSection u.property hP (one_low _) x)).symm
  rw [eq]
  exact (Bundle.compact_lower hQ (Nat.lt_succ_self m)).comp_clm G

public theorem compact_sub {D'}
    (h : FirstOrder P Q D σ) (h' : FirstOrder P Q D' σ)
    (hP : P.Regular ⊤) (hQ : Q.Regular ⊤) :
    IsCompactOperator ⇑(sobolevOperator m P Q D - sobolevOperator m P Q D') := by
  have eq : sobolevOperator m P Q D - sobolevOperator m P Q D' = sobolevOperator m P Q (D - D') := by
    ext u x
    rw [sub_apply, HilbertSections.val_sub, Pi.sub_apply,
      apply h hP hQ, apply h' hP hQ, apply (h.minus h') hP hQ]
    rfl
  rw [eq]
  exact compact (h.minus h') hP hQ (sub_self _)

end Yamabe.Elliptic.SobolevRealization

end OAI

namespace OAI

public section

set_option maxSynthPendingDepth 8

namespace Yamabe.Elliptic

open Manifolds Sobolev
open scoped NormedInstances

sobModels X E

variable {V W : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

variable {P : VectorBundle X V} {Q : VectorBundle X W} {m : ℕ} [HighOrder m]

section
variable {T : Type} [TopologicalSpace T] [Space T]
variable {s : Set T}
variable {D : T → (X → V) → X → W} {σ : T → X → (E →L[ℝ] ℝ) → V → W}

/-- The operator acts on mixed-regularity families of germs. -/
theorem FirstOrderFamilyOn.mix (h : FirstOrderFamilyOn P Q D σ s)
    (hP : P.Regular ⊤) (hQ : Q.Regular ⊤)
    {n : ℕ∞} {t : T} (ht : t ∈ s) {x : X} {u : T → X → V}
    (hu : P.MixedSectionWithin n (m+1) u s t x) :
    Q.MixedSectionWithin n m (fun p => D p (u p)) s t x :=
  SobolevRealization.mix (m := m) h hP hQ ht hu

/-- Smoothness of the Sobolev realization of a smooth family. -/
theorem FirstOrderFamilyOn.sobolevOperator_smooth [CompactSpace X]
    (h : FirstOrderFamilyOn P Q D σ s) (hP : P.Regular ⊤) (hQ : Q.Regular ⊤) :
    SmoothOn ⊤ (fun t => sobolevOperator m P Q (D t)) s :=
  SobolevRealization.smooth (m := m) h hP hQ

end

variable [CompactSpace X]
variable {D : (X → V) → X → W} {σ : X → (E →L[ℝ] ℝ) → V → W}

theorem FirstOrder.sobolev (h : FirstOrder P Q D σ) (hP : P.Regular ⊤) (hQ : Q.Regular ⊤)
    {u : X → V} (hu : P.SobolevSection (m+1) u) :
    Q.SobolevSection m (D u) :=
  SobolevRealization.sobolev (m := m) h hP hQ hu

/-- Pointwise action of the Sobolev realization. -/
theorem FirstOrder.sobolevOperator_apply (h : FirstOrder P Q D σ) (hP : P.Regular ⊤)
    (hQ : Q.Regular ⊤)
    (u : P.SobolevSections (m+1)) (x : X) :
    sobolevOperator m P Q D u x = D u x :=
  SobolevRealization.apply (m := m) h hP hQ u x

/-- Compactness for zero symbol. -/
theorem FirstOrder.sobolevOperator_compact (h : FirstOrder P Q D σ) (hP : P.Regular ⊤)
    (hQ : Q.Regular ⊤)
    (hσ : σ = 0) :
    IsCompactOperator (sobolevOperator m P Q D) :=
  SobolevRealization.compact (m := m) h hP hQ hσ

/-- Compact difference for two operators with the same symbol. -/
theorem FirstOrder.sobolevOperator_compact_sub {D'}
    (h : FirstOrder P Q D σ) (h' : FirstOrder P Q D' σ)
    (hP : P.Regular ⊤) (hQ : Q.Regular ⊤) :
    IsCompactOperator ⇑(sobolevOperator m P Q D - sobolevOperator m P Q D') :=
  SobolevRealization.compact_sub (m := m) h h' hP hQ

end Yamabe.Elliptic

end

end OAI
