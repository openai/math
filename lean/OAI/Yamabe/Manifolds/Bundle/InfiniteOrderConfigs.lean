module
public import OAI.Yamabe.Manifolds.Bundle.ConnectionRegularity
public import OAI.Yamabe.Manifolds.BundleTangentRegularity
public import OAI.Yamabe.Manifolds.Bundle.SectionComposition
public import OAI.Yamabe.Manifolds.Bundle.ConfigRegularity

namespace OAI

/-! # Infinite regularity from finite regularity -/

public section

open Set Filter Topology
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe.Manifolds.Bundle

variable {X : Type*} [TopologicalSpace X] [Space X]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Model X E] [RegularModel X ⊤]
  {G : Type*} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  {P : Bundle X G} {A : Connection X G} {s : Set X} {x : X}

theorem smoothConnectionWithin_top (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.RegularWithin ⊤ s x) :
    P.SmoothConnectionWithin ⊤ A s x ↔ ∀ᶠ y in 𝓝[s] x, ∀ k : ℕ, P.SmoothConnectionWithin k A s y := by
  constructor
  · exact fun h => (h.eventually hs hP).mono fun _ hy _ => hy.of_le le_top
  intro h
  have hQ : ((tangentBundle X).hom (1 : VectorBundle X (Lie G))).RegularWithin ⊤ s x :=
    (regular_tangentBundle X).regularWithin.hom regularWithin_one
  rw [SmoothConnectionWithin, smoothSectionWithin_iff, smoothWithin_iff_of_mem hx]
  filter_upwards [h, self_mem_nhdsWithin, hP.eventually, hP.eventually_frame, hQ.eventually_frame]
    with y hA hy hPy hfr hfr'
  exact fits_top.mpr fun k =>
    (((hA k).potentialWithin hy hs (hPy.of_le le_top) (hfr.of_le le_top)).coord (hfr'.of_le le_top)).fits

theorem smoothConnectionAt_top (hP : P.RegularAt ⊤ x) :
    P.SmoothConnectionAt ⊤ A x ↔ ∀ᶠ y in 𝓝 x, ∀ k : ℕ, P.SmoothConnectionAt k A y := by
  simpa only [SmoothConnectionAt, nhdsWithin_univ] using smoothConnectionWithin_top (A := A) (mem_univ x) uniqueDiffOnLeaves_univ hP

theorem smoothConnectionOn_top (hs : UniqueDiffOnLeaves s) (hP : P.RegularOn ⊤ s) :
    P.SmoothConnectionOn ⊤ A s ↔ ∀ k : ℕ, P.SmoothConnectionOn k A s :=
  ⟨fun h _ => h.of_le le_top,
   fun h x hx => (smoothConnectionWithin_top hx hs (hP x hx)).mpr
    (eventually_nhdsWithin_of_forall fun y hy k => h k y hy)⟩

theorem smoothConnection_top (hP : P.Regular ⊤) :
    P.SmoothConnection ⊤ A ↔ ∀ k : ℕ, P.SmoothConnection k A :=
  ⟨fun h _ => h.of_le le_top,
   fun h x => (smoothConnectionAt_top (hP x)).mpr (Eventually.of_forall fun y k => h k y)⟩

end Yamabe.Manifolds.Bundle

end
end OAI

namespace OAI

/-! # Infinite regularity from all finite orders -/

public section
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

open Filter Topology Set

namespace Yamabe.Manifolds.Bundle
open Yamabe.Monopole

variable {X : Type} [TopologicalSpace X] [Space X]
  {E : Type} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [RegularModel X ⊤]
  {P : Bundle X SpinGaugeGroup} {a : Configuration X} {s : Set X} {x : X}

theorem smoothConfigWithin_top (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hP : P.RegularWithin ⊤ s x) :
    P.SmoothConfigWithin ⊤ a s x ↔ ∀ᶠ y in 𝓝[s] x, ∀ k : ℕ, P.SmoothConfigWithin k a s y :=
  ⟨fun h => (h.eventually hs hP).mono fun _ hy _ => hy.of_le le_top,
   fun h => SmoothConfigWithin.mk
    ((smoothConnectionWithin_top hx hs hP.adjointGaugeBundle).mpr (h.mono fun _ hy k => (hy k).A))
    (smoothSectionWithin_of_eventually_forall_nat hx hP.positiveSpinors (h.mono fun _ hy k _ => (hy k).v))⟩

theorem smoothConfigAt_top (hP : P.RegularAt ⊤ x) :
    P.SmoothConfigAt ⊤ a x ↔ ∀ᶠ y in 𝓝 x, ∀ k : ℕ, P.SmoothConfigAt k a y := by
  simpa only [smoothConfigWithin_univ, nhdsWithin_univ] using smoothConfigWithin_top (a := a) (mem_univ x) uniqueDiffOnLeaves_univ hP

theorem smoothConfigOn_top (hs : UniqueDiffOnLeaves s) (hP : P.RegularOn ⊤ s) :
    P.SmoothConfigOn ⊤ a s ↔ ∀ k : ℕ, P.SmoothConfigOn k a s :=
  ⟨fun h _ => h.of_le le_top,
   fun h => SmoothConfigOn.mk
    ((smoothConnectionOn_top hs hP.adjointGaugeBundle).mpr fun k => (h k).A)
    ((smoothSectionOn_top hP.positiveSpinors).mpr fun k => (h k).v)⟩

theorem smoothConfig_top (hP : P.Regular ⊤) :
    P.SmoothConfig ⊤ a ↔ ∀ k : ℕ, P.SmoothConfig k a := by
  simpa only [smoothConfigOn_univ] using smoothConfigOn_top (a := a) uniqueDiffOnLeaves_univ hP.regularOn

end Yamabe.Manifolds.Bundle

end

end OAI
