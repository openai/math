module

public import OAI.Yamabe.Manifolds.Bundle.SobolevSpace
public import OAI.Yamabe.Sobolev.Domain
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import OAI.Yamabe.Sobolev.Atlas.SectionGenerators
import OAI.Yamabe.Sobolev.Atlas.HilbertSpaces
import OAI.Yamabe.Manifolds.Bundle.SobolevFamilies
import OAI.Yamabe.Sobolev.MixedTrace
import OAI.Yamabe.Sobolev.CompactEmbedding
import OAI.Yamabe.Manifolds.Bundle.Tensors
import OAI.Yamabe.Manifolds.BundleLinearEquiv

namespace OAI

/-!
# High-order Sobolev sections

Local Fourier representations give density of smooth sections and compactness
of the inclusion at lower orders. Pulling back the local data gives surjectivity
of restriction along an embedding of equal dimension.
-/

public noncomputable section
namespace Yamabe

open Sobolev.Atlas Manifolds Sobolev Filter TopologicalSpace
open scoped Topology

variable {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {m : ℕ} [HighOrder m] {n : ℕ∞}

section
sobDomain X

section
variable [CompactSpace X] {P : Type} [TopologicalSpace P] [Space P]
  {s : Set P} {p : P}
  {V : VectorBundle X E} {f : X → E} {F : P → X → E}

namespace Manifolds.Bundle

theorem sob_iff (hV : V.Regular ⊤) :
    V.SobolevSection m f ↔ ∀ x, V.MixedSection ⊤ m (fun (_ : ℝ) => f) 0 x := by
  cases domain X
  obtain ⟨_, _, _, _, A, ha⟩ := CoordinateCover.exists_good hV
  exact ha.sobolev_iff f

theorem mixedSectionWithin_iff (hV : V.Regular ⊤) :
    (∀ x, V.MixedSectionWithin n m F s p x) ↔
    (∀ᶠ q in 𝓝[insert p s] p, V.SobolevSection m (F q)) ∧
    SmoothWithin n (fun q => V.toSobolev m (F q)) s p := by
  cases domain X
  obtain ⟨_, _, _, _, A, ha⟩ := CoordinateCover.exists_good hV
  exact ha.mixedRegularity_iff

theorem mixedSection_iff (hV : V.Regular ⊤) :
    (∀ x, V.MixedSection n m F p x) ↔
    (∀ᶠ q in 𝓝 p, V.SobolevSection m (F q)) ∧
    SmoothAt n (fun q => V.toSobolev m (F q)) p := by
  simpa only [Set.insert_eq_of_mem (Set.mem_univ p), nhdsWithin_univ]
    using! (mixedSectionWithin_iff (m := m) (n := n) (s := Set.univ) (F := F) (p := p) hV)

theorem smoothWithin_iff_mixedSectionWithin {g : P → V.SobolevSections m} (hV : V.Regular ⊤) :
    SmoothWithin n g s p ↔ ∀ x, V.MixedSectionWithin n m (fun q => (g q).val) s p x := by
  rw [mixedSectionWithin_iff hV]
  simp only [toSobolev_val]
  exact (and_iff_right (Eventually.of_forall fun _ => (g _).property)).symm

theorem smoothAt_iff_mixedSection {g : P → V.SobolevSections m} (hV : V.Regular ⊤) :
    SmoothAt n g p ↔ ∀ x, V.MixedSection n m (fun q => (g q).val) p x := smoothWithin_iff_mixedSectionWithin hV

end Manifolds.Bundle

namespace Sobolev

theorem sob_iff :
    (1 : VectorBundle X E).SobolevSection m f ↔ ∀ x, MixedRegularity ⊤ m (fun (_ : ℝ) => f) 0 x := Bundle.sob_iff Bundle.regular_one

theorem mixedRegularityWithin_iff :
    (∀ x, MixedRegularityWithin n m F s p x) ↔
    (∀ᶠ q in 𝓝[insert p s] p, (1 : VectorBundle X E).SobolevSection m (F q)) ∧
    SmoothWithin n (fun q => (1 : VectorBundle X E).toSobolev m (F q)) s p := Bundle.mixedSectionWithin_iff Bundle.regular_one

theorem mixedRegularity_iff :
    (∀ x, MixedRegularity n m F p x) ↔
    (∀ᶠ q in 𝓝 p, (1 : VectorBundle X E).SobolevSection m (F q)) ∧
    SmoothAt n (fun q => (1 : VectorBundle X E).toSobolev m (F q)) p := Bundle.mixedSection_iff Bundle.regular_one

theorem sw_iff_mixedRegularityWithin {g : P → (1 : VectorBundle X E).SobolevSections m} :
    SmoothWithin n g s p ↔ ∀ x, MixedRegularityWithin n m (fun q => (g q).val) s p x := Bundle.smoothWithin_iff_mixedSectionWithin Bundle.regular_one

theorem sa_iff_mixedRegularity {g : P → (1 : VectorBundle X E).SobolevSections m} :
    SmoothAt n g p ↔ ∀ x, MixedRegularity n m (fun q => (g q).val) p x := Bundle.smoothAt_iff_mixedSection Bundle.regular_one

end Sobolev
end

namespace Manifolds.Bundle
variable [CompactSpace X] {V : VectorBundle X E} {u : X → E}

theorem SmoothSection.sob (hf : V.SmoothSection ⊤ u) (hV : V.Regular ⊤) :
    V.SobolevSection m u := by
  apply (sob_iff hV).mpr
  intro x
  exact MixedSectionWithin.space (SmoothWithin.of_le (hf x) le_top)

theorem SobolevSection.smoothSection (hf : V.SobolevSection m u) (hV : V.Regular ⊤) {k : ℕ∞}
    (hk : k + 4 ≤ m) :
    V.SmoothSection k u := by
  intro x
  cases k with
  | top => simp at hk
  | coe k =>
    exact MixedSectionWithin.right ((sob_iff hV).mp hf x)
      ((show k+3 ≤ k+4 by omega).trans (by exact_mod_cast hk))

theorem smoothSection_of_sob (hV : V.Regular ⊤) (a : ℕ) (hf : ∀ k, a ≤ k → V.SobolevSection k u) :
    V.SmoothSection ⊤ u := by
  intro x
  apply smoothAt_iff.mpr
  cases domain X
  filter_upwards [CoordinateCover.eventually_frame hV x] with y hy
  apply fits_top.mpr
  intro k
  have : HighOrder (a+k+16) := ⟨by omega⟩
  have hm := (sob_iff hV).mp (hf (a+k+16) (by omega)) y
  have ht := (MixedSectionWithin.frame (SmoothWithin.of_le hy le_top)).mp hm
  exact SmoothAt.fits (ht.right (r := k) (by omega))

theorem dense_smoothSection (hV : V.Regular ⊤) : Dense {u : V.SobolevSections m | V.SmoothSection ⊤ u} := by
  cases domain X
  obtain ⟨ι, κ, _, _, A, ha⟩ := CoordinateCover.exists_good hV
  obtain ⟨L, hL, _, hR⟩ := ha.clm m
  have dense : Dense (Set.pi Set.univ (fun _ : κ =>
      {u : Modes ι E (m:ℝ) | ∀ t, ∃ v : Modes ι E t, v.coef = u.coef})) :=
    dense_pi _ fun _ _ => Modes.dense_exists_coef
  apply (hR.surjective.denseRange.dense_image L.continuous dense).mono
  rintro _ ⟨u, hu, rfl⟩
  rw [Set.mem_ofPred, hL]
  apply smoothSection_of_sob hV 16
  intro k hk
  have : HighOrder k := ⟨hk⟩
  choose v hv using fun i => @hu i (Set.mem_univ _) k
  have eq : A.sectionGenerator m u = A.sectionGenerator k v := by
    funext x
    simp only [CoordinateCover.sectionGenerator, Modes.eval, hv]
  rw [eq]
  exact ha.sobolev_sectionGenerator v

variable {l : ℕ} [HighOrder l]

theorem SobolevSection.lower (hf : V.SobolevSection m u) (hV : V.Regular ⊤) (h : l ≤ m) :
    V.SobolevSection l u :=
  (sob_iff hV).mpr (fun x => ((sob_iff hV).mp hf x).lower h)

theorem lower_val (hV : V.Regular ⊤) (h : l ≤ m) (u : V.SobolevSections m) :
    (V.lower m l u).val = u.val := lower_spec (fun _ hf => SobolevSection.lower hf hV h) u

theorem lower_apply (hV : V.Regular ⊤) (h : l ≤ m) (u : V.SobolevSections m) (x : X) :
    V.lower m l u x = u x := congrFun (lower_val hV h u) x

theorem injective_lower (hV : V.Regular ⊤) (h : l ≤ m) :
    Function.Injective (V.lower m l) := by
  intro u v eq
  apply HilbertSections.val_injective
  rw [← lower_val hV h u, ← lower_val hV h v, eq]

theorem compact_lower (hV : V.Regular ⊤) (h : l < m) :
    IsCompactOperator (V.lower m l) := by
  cases domain X
  obtain ⟨ι, κ, _, _, A, ha⟩ := CoordinateCover.exists_good hV
  obtain ⟨L, hL, _, hR⟩ := ha.clm m
  obtain ⟨L', hL', -⟩ := ha.clm l
  apply compact_of_surjective L hR.surjective
  have hr : (l:ℝ) < m := by exact_mod_cast h
  have eq : V.lower m l ∘ L = L' ∘ (fun u i => Modes.lower hr.le (u i)) := by
    funext u
    apply HilbertSections.val_injective
    rw [Function.comp_apply, Function.comp_apply, lower_val hV h.le, hL, hL']
    funext x
    simp only [CoordinateCover.sectionGenerator, Modes.eval, Modes.coef_lower]
  rw [eq]
  exact (compact_pointwise (Modes.isCompactOperator_lower hr)).clm_comp L'

theorem denseRange_lower (hV : V.Regular ⊤) (h : l ≤ m) :
    DenseRange (V.lower m l) := by
  apply (dense_smoothSection hV).mono
  intro u hu
  exact ⟨⟨u.val, SmoothSection.sob hu hV⟩, HilbertSections.val_injective (lower_val hV h _)⟩

theorem secondCountableTopology_H (m : ℕ) [HighOrder m] (hV : V.Regular ⊤) :
    SecondCountableTopology (V.SobolevSections m) :=
  secondCountableTopology_of_compact_denseRange (V.lower (m+1) m)
    (compact_lower hV (Nat.lt_succ_self _))
    (denseRange_lower hV (Nat.le_succ _))

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {W : VectorBundle X F}

theorem sob_sum_iff (hV : V.Regular ⊤) (hW : W.Regular ⊤) {f : X → E × F} :
    (V.sum W).SobolevSection m f ↔ V.SobolevSection m (fun x => (f x).1) ∧ W.SobolevSection m (fun x => (f x).2) := by
  rw [sob_iff (hV.sum hW), sob_iff hV, sob_iff hW, ← forall_and]
  exact forall_congr' fun x => ⟨fun h => ⟨h.fst,h.snd⟩, fun ⟨a,b⟩ => a.prodMk b⟩

section
variable {g : X → E →L[ℝ] F}

theorem SobolevSection.clm_apply (hg : (V.hom W).SobolevSection m g) (hu : V.SobolevSection m u)
    (hV : V.Regular ⊤) (hW : W.Regular ⊤) :
    W.SobolevSection m (fun x => g x (u x)) := (sob_iff hW).mpr fun x =>
    ((sob_iff (hV.hom hW)).mp hg x).clm_apply ((sob_iff hV).mp hu x)

theorem mapSobolev_apply (hV : V.Regular ⊤) (hW : W.Regular ⊤)
    (hg : (V.hom W).SobolevSection m g) (u : V.SobolevSections m) (x : X) :
    V.mapSobolev W m g u x = g x (u x) := mapSobolev_spec (fun v => SobolevSection.clm_apply hg v.property hV hW) u x

theorem bijective_mapSobolev (hV : V.Regular ⊤) (hW : W.Regular ⊤)
    (hg : (V.hom W).SobolevSection m g) (hb : ∀ x, Function.Bijective (g x)) :
    Function.Bijective (V.mapSobolev W m g) := by
  constructor
  · intro u v eq
    apply HilbertSections.ext
    intro x
    apply (hb x).1
    rw [← mapSobolev_apply hV hW hg, ← mapSobolev_apply hV hW hg, eq]
  · let e (x) := ContinuousLinearEquiv.ofBijective (g x)
      (LinearMap.ker_eq_bot.mpr (hb x).1) (LinearMap.range_eq_top.mpr (hb x).2)
    let i x := (e x).symm.toContinuousLinearMap
    have hi : (W.hom V).SobolevSection m i := by
      apply (sob_iff (hW.hom hV)).mpr
      intro x
      have h := (sob_iff (hV.hom hW)).mp hg x
      let F y := ((V.frame x y).trans (e y)).trans (W.frame x y).symm
      change MixedRegularityWithin _ _ (fun _ y => (F y).toContinuousLinearMap) _ _ _ at h
      change MixedRegularityWithin _ _ (fun _ y => (F y).symm.toContinuousLinearMap) _ _ _
      simpa only [ContinuousLinearMap.inverse_equiv] using
        h.post (smoothAt_clm_inverse ⟨F x, rfl⟩)
    intro v
    refine ⟨W.mapSobolev V m i v, HilbertSections.ext fun x => ?_⟩
    rw [mapSobolev_apply hV hW hg, mapSobolev_apply hW hV hi]
    exact (e x).apply_symm_apply _
end

variable {P : Type} [TopologicalSpace P] [Space P]
  {s : Set P} {p : P} {g : P → X → E →L[ℝ] F}

theorem smoothWithin_mapSobolev (hV : V.Regular ⊤) (hW : W.Regular ⊤)
    (hg : ∀ x, (V.hom W).MixedSectionWithin n m g s p x) :
    SmoothWithin n (fun q => V.mapSobolev W m (g q)) s p := by
  obtain ⟨L, hL⟩ := hom_continuous
    (fun u : (V.hom W).SobolevSections m => V.mapSobolev W m u.val)
    (fun u => mapSobolev_apply hV hW u.property)
  obtain ⟨ev, hs⟩ := (mixedSectionWithin_iff (hV.hom hW)).mp hg
  apply ((Smooth.of_contDiff L.contDiff).comp_smoothWithin hs).congr_of_eventuallyEq_insert
  filter_upwards [ev] with q hq
  rw [Function.comp_apply, hL, val_toSobolev hq]

theorem smoothAt_mapSobolev (hV : V.Regular ⊤) (hW : W.Regular ⊤)
    (hg : ∀ x, (V.hom W).MixedSection n m g p x) :
    SmoothAt n (fun q => V.mapSobolev W m (g q)) p := smoothWithin_mapSobolev hV hW hg

end Manifolds.Bundle

end

namespace Manifolds.Bundle

sobModels X D
sobModels Y D'

variable [CompactSpace X] [CompactSpace Y] {V : VectorBundle X E} {u : X → E}

theorem SobolevSection.pull (hu : V.SobolevSection m u) (hV : V.Regular ⊤) {f : Y → X}
    (hf : Smooth ⊤ f) (hd : ∀ y, Function.Bijective (diff f y)) :
    (V.pull f).SobolevSection m (fun y => u (f y)) := (sob_iff (hV.pull hf)).mpr fun y =>
    ((sob_iff hV).mp hu (f y)).pull (hf y) (hd y).2

theorem pullSobolev_apply (hV : V.Regular ⊤) {f : Y → X}
    (hf : Smooth ⊤ f) (hd : ∀ y, Function.Bijective (diff f y))
    (u : V.SobolevSections m) (y : Y) : V.pullSobolev f m u y = u (f y) :=
  pullSobolev_spec (fun v => SobolevSection.pull v.property hV hf hd) u y

theorem surjective_pullSobolev (hV : V.Regular ⊤) {f : Y → X}
    (hf : Smooth ⊤ f) (hd : ∀ y, Function.Bijective (diff f y))
    (hi : Function.Injective f) :
    Function.Surjective (V.pullSobolev f m) := by
  obtain ⟨ι, κ, _, _, A, ha⟩ := CoordinateCover.exists_good hV
  intro v
  let hp := ha.pull hf hd hi
  obtain ⟨u, hu⟩ := ((hp.sobolev_iff _).trans (hp.range _)).mp v.property
  refine ⟨⟨_, ha.sobolev_sectionGenerator u⟩, HilbertSections.ext fun y => ?_⟩
  rw [pullSobolev_apply hV hf hd]
  exact congrFun hu y

end Manifolds.Bundle
end Yamabe

end

end OAI
