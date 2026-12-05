module

public import OAI.Yamabe.Manifolds.Bundle.VectorBundle
import OAI.Yamabe.Manifolds.Bundle.VectorSections

namespace OAI

/-!
# A continuity test

To prove continuity of a functional along a family depending continuously
on parameters and having sufficient regularity locally in the variables,
it can help to vary two parameters independently. We record a lemma
to reduce to the smooth-parametrization, globally-regular case.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

namespace Yamabe.Localization.Energy.OrbitDistance
open Manifolds Set
open scoped Yamabe.NormedInstances

public theorem decouple
    {X Y T V : Type} [TopologicalSpace X] [Space X] [CompactSpace X]
    [TopologicalSpace Y] [Space Y] [TopologicalSpace T] [Space T]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {P : VectorBundle X V} {f : T → Y} {v : T × X → V} {i : T}
    (g : Y → T → ℝ)
    (hP : P.Regular 0)
    (hf : Continuous f)
    (hv : ∀ x, (P.pull Prod.snd).SmoothSectionAt 0 v (i, x))
    (test : ∀ {R : Type} [TopologicalSpace R] [Space R] {y : R → Y} {t : R → T},
      Smooth ⊤ y →
      (P.pull Prod.snd).SmoothSection 0 (fun p => v (t p.1, p.2)) →
      Continuous (fun r => g (y r) (t r))) :
    ContinuousAt (fun j => g (f j) j) i := by
  have htop : IsOpen {p | (P.pull Prod.snd).SmoothSectionAt 0 v p} := Bundle.isOpen_smoothSectionAt (hP.pull smooth_snd)
  obtain ⟨U, W, hU, -, hi, hW, hVW⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := i)) isCompact_univ htop (by
      rintro ⟨j, x⟩ ⟨hj, -⟩
      obtain rfl : j = i := hj
      exact hv x)
  have hc : Continuous (fun p : Y × U => g p.1 p.2) := by
    apply test (t := fun p : Y × U => p.2.val) smooth_fst
    let φ : (Y × U) × X → T × X := fun p => (p.1.2, p.2)
    have hφ : Smooth 0 φ := (smooth_subtype_val.comp smooth_fst.snd).prodMk smooth_snd
    intro p
    have va : (P.pull Prod.snd).SmoothSectionAt 0 v (φ p) := hVW ⟨p.1.2.property, hW (mem_univ _)⟩
    exact va.pull (hφ p)
  have hon : ContinuousOn (fun j => g (f j) j) U :=
    continuousOn_iff_continuous_domRestrict.mpr
      (hc.comp ((hf.comp continuous_subtype_val).prodMk continuous_id))
  exact hon.continuousAt (hU.mem_nhds (hi rfl))

end Yamabe.Localization.Energy.OrbitDistance

end OAI
