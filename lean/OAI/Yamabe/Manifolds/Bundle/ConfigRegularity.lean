module
public import OAI.Yamabe.Monopole.ConfigurationJoin
public import OAI.Yamabe.Manifolds.Bundle.Projections
public import OAI.Yamabe.Manifolds.Bundle.SpinorNorm
public import OAI.Yamabe.Manifolds.BundleTangentRegularity

namespace OAI

/-! # Configuration regularity API

The configurations form an affine space modeled on sections of `B.configDifferences`.
-/

public section

open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

open Filter Topology

namespace Yamabe.Manifolds.Bundle
open Yamabe.Monopole

variable {X : Type} [TopologicalSpace X] [Space X]
  {B : Bundle X SpinGaugeGroup} {m n : ℕ∞} {s : Set X} {x : X}

/-! ## Output sections -/

section output
variable {w : Output X}

theorem smoothSectionWithin_equationTarget_iff : B.equationTarget.SmoothSectionWithin n w s x ↔
    B.selfDualForms.SmoothSectionWithin n (fun y => (w y).1) s x ∧ B.negativeSpinors.SmoothSectionWithin n (fun y => (w y).2) s x := by
  unfold equationTarget
  exact ⟨fun h => ⟨h.fst, h.snd⟩, fun h => h.1.prodMk h.2⟩

@[aos]
theorem SmoothSectionWithin.equationTarget_selfDualForms
    (h : B.equationTarget.SmoothSectionWithin n w s x) : B.selfDualForms.SmoothSectionWithin n
    (fun y => (w y).1) s x :=
  (smoothSectionWithin_equationTarget_iff.mp h).1

@[aos]
theorem SmoothSectionWithin.equationTarget_negativeSpinors
    (h : B.equationTarget.SmoothSectionWithin n w s x) : B.negativeSpinors.SmoothSectionWithin n
    (fun y => (w y).2) s x :=
  (smoothSectionWithin_equationTarget_iff.mp h).2

@[aos]
theorem SmoothSectionWithin.equationTarget
    (h₁ : B.selfDualForms.SmoothSectionWithin n (fun y => (w y).1) s x)
    (h₂ : B.negativeSpinors.SmoothSectionWithin n (fun y => (w y).2) s x) :
    B.equationTarget.SmoothSectionWithin n w s x :=
  smoothSectionWithin_equationTarget_iff.mpr ⟨h₁, h₂⟩

end output

variable {E : Type} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {z z' : Configuration X}

/-! ## Sections of configuration difference bundle -/

@[aos]
theorem RegularWithin.configDifferences [RegularModel X (n+1)] (h : B.RegularWithin n s x) :
    B.configDifferences.RegularWithin n s x := by
  have ht : (tangentBundle X).RegularWithin n s x := (regular_tangentBundle X).regularWithin
  exact (ht.hom h.gaugeAlgebraBundle).sum h.positiveSpinors

theorem smoothSectionWithin_configDifferences_iff :
    B.configDifferences.SmoothSectionWithin n z s x ↔
    ((tangentBundle X).hom B.gaugeAlgebraBundle).SmoothSectionWithin n z.A s x ∧ B.positiveSpinors.SmoothSectionWithin n z.v s x := by
  unfold configDifferences
  exact ⟨fun h => ⟨h.fst, h.snd⟩, fun h => h.1.prodMk h.2⟩

@[aos]
theorem SmoothSectionWithin.A (h : B.configDifferences.SmoothSectionWithin n z s x) :
    ((tangentBundle X).hom B.gaugeAlgebraBundle).SmoothSectionWithin n z.A s x :=
  (smoothSectionWithin_configDifferences_iff.mp h).1

@[aos]
theorem SmoothSectionWithin.v (h : B.configDifferences.SmoothSectionWithin n z s x) :
    B.positiveSpinors.SmoothSectionWithin n z.v s x :=
  (smoothSectionWithin_configDifferences_iff.mp h).2

@[aos]
theorem SmoothSectionWithin.configDifferences
    (hA : ((tangentBundle X).hom B.gaugeAlgebraBundle).SmoothSectionWithin n z.A s x)
    (hv : B.positiveSpinors.SmoothSectionWithin n z.v s x) :
    B.configDifferences.SmoothSectionWithin n z s x :=
  smoothSectionWithin_configDifferences_iff.mpr ⟨hA, hv⟩

/-! ## Configurations -/

section pair
variable {a : Connection X AdjointGaugeGroup} {u : X → Spinor}

@[jet, aos]
theorem SmoothSectionWithin.configDifferences_pair
    (ha : ((tangentBundle X).hom B.gaugeAlgebraBundle).SmoothSectionWithin n a s x)
    (hu : B.positiveSpinors.SmoothSectionWithin n u s x) :
    B.configDifferences.SmoothSectionWithin n (Configuration.pair a u) s x :=
  smoothSectionWithin_configDifferences_iff.mpr ⟨ha, hu⟩

@[jet, aos]
theorem SmoothConfigWithin.pair (ha : B.adjointGaugeBundle.SmoothConnectionWithin n a s x)
    (hu : B.positiveSpinors.SmoothSectionWithin n u s x) :
    B.SmoothConfigWithin n (Configuration.pair a u) s x :=
  ⟨ha, hu⟩

end pair

@[simp] theorem smoothConfigWithin_univ : B.SmoothConfigWithin n z Set.univ x ↔ B.SmoothConfigAt n z x := Iff.rfl
@[simp] theorem smoothConfigOn_univ : B.SmoothConfigOn n z Set.univ ↔ B.SmoothConfig n z := by
  simp [SmoothConfigOn, SmoothConfig]

theorem SmoothConfigOn.smoothConfigWithin (h : B.SmoothConfigOn n z s) (hx : x ∈ s) :
    B.SmoothConfigWithin n z s x := h x hx
theorem SmoothConfig.smoothConfigAt (h : B.SmoothConfig n z) : B.SmoothConfigAt n z x := h x

@[aos]
theorem SmoothConfigWithin.of_le (h : B.SmoothConfigWithin n z s x) (hm : m ≤ n) :
    B.SmoothConfigWithin m z s x :=
  ⟨h.A.of_le hm, h.v.of_le hm⟩

theorem SmoothConfigWithin.congr_of_eventuallyEq (h : B.SmoothConfigWithin n z s x) (hx : x ∈ s)
    (h' : z' =ᶠ[𝓝[s] x] z) : B.SmoothConfigWithin n z' s x := by
  exact ⟨h.A.congr_of_eventuallyEq hx (h'.fun_comp Prod.fst),
    h.v.congr_of_eventuallyEq_of_mem (h'.fun_comp Prod.snd) hx⟩

theorem SmoothConfigAt.congr_of_eventuallyEq (h : B.SmoothConfigAt n z x)
    (h' : z' =ᶠ[𝓝 x] z) : B.SmoothConfigAt n z' x :=
  SmoothConfigWithin.congr_of_eventuallyEq h (Set.mem_univ x) (by rwa [nhdsWithin_univ])

theorem SmoothConfigWithin.congr (h : B.SmoothConfigWithin n z s x) (hx : x ∈ s)
    (h' : Set.EqOn z' z s) :
    B.SmoothConfigWithin n z' s x :=
  h.congr_of_eventuallyEq hx (eventually_nhdsWithin_of_forall fun _ hy => h' hy)

theorem SmoothConfigOn.congr (h : B.SmoothConfigOn n z s) (h' : Set.EqOn z' z s) :
    B.SmoothConfigOn n z' s :=
  fun x hx => (h x hx).congr hx h'

section mono
variable [RegularModel X 1] {r : Set X}

theorem SmoothConfigWithin.mono_of_mem_nhdsWithin (h : B.SmoothConfigWithin n z s x)
    (hx : x ∈ r) (hr : UniqueDiffOnLeaves r) (hs : UniqueDiffOnLeaves s) (hrs : s ∈ 𝓝[r] x) (hB : B.RegularWithin 1 s x) :
    B.SmoothConfigWithin n z r x :=
  ⟨h.A.mono_of_mem_nhdsWithin hx hr hs hrs hB.adjointGaugeBundle, h.v.mono_of_mem_nhdsWithin hrs⟩

theorem SmoothConfigWithin.mono (h : B.SmoothConfigWithin n z s x)
    (hx : x ∈ r) (hr : UniqueDiffOnLeaves r) (hs : UniqueDiffOnLeaves s) (hrs : r ⊆ s) (hB : B.RegularWithin 1 s x) :
    B.SmoothConfigWithin n z r x :=
  h.mono_of_mem_nhdsWithin hx hr hs (mem_of_superset self_mem_nhdsWithin hrs) hB

theorem SmoothConfigAt.smoothConfigWithin (h : B.SmoothConfigAt n z x) (hx : x ∈ s)
    (hs : UniqueDiffOnLeaves s) (hB : B.RegularAt 1 x) :
    B.SmoothConfigWithin n z s x :=
  SmoothConfigWithin.mono h hx hs uniqueDiffOnLeaves_univ (Set.subset_univ s) hB

theorem SmoothConfig.smoothConfigWithin (h : B.SmoothConfig n z) (hx : x ∈ s)
    (hs : UniqueDiffOnLeaves s) (hB : B.RegularAt 1 x) :
    B.SmoothConfigWithin n z s x :=
  (h x).smoothConfigWithin hx hs hB

theorem SmoothConfig.smoothConfigOn (h : B.SmoothConfig n z) (hs : UniqueDiffOnLeaves s)
    (hB : B.Regular 1) :
    B.SmoothConfigOn n z s :=
  fun x hx => h.smoothConfigWithin hx hs (hB x)

theorem SmoothConfigOn.mono (h : B.SmoothConfigOn n z s)
    (hr : UniqueDiffOnLeaves r) (hs : UniqueDiffOnLeaves s) (hrs : r ⊆ s) (hB : B.RegularOn 1 s) :
    B.SmoothConfigOn n z r :=
  fun x hx => (h x (hrs hx)).mono hx hr hs hrs (hB x (hrs hx))

theorem smoothConfigWithin_iff_smoothConfigAt (hs : s ∈ 𝓝 x) :
    B.SmoothConfigWithin n z s x ↔ B.SmoothConfigAt n z x := by
  change _ ↔ B.adjointGaugeBundle.SmoothConnectionAt n z.A x ∧ B.positiveSpinors.SmoothSectionAt n z.v x
  rw [SmoothConfigWithin, smoothConnectionWithin_of_mem_nhds hs, smoothSectionWithin_iff_smoothSectionAt hs]

theorem SmoothConfigWithin.smoothConfigAt (h : B.SmoothConfigWithin n z s x) (hs : s ∈ 𝓝 x) :
    B.SmoothConfigAt n z x :=
  (smoothConfigWithin_iff_smoothConfigAt hs).mp h

theorem SmoothConfigOn.smoothConfigAt (h : B.SmoothConfigOn n z s) (hs : s ∈ 𝓝 x) :
    B.SmoothConfigAt n z x :=
  (h x (mem_of_mem_nhds hs)).smoothConfigAt hs

variable [RegularModel X (n+1)]

theorem SmoothConfigWithin.eventually (h : B.SmoothConfigWithin n z s x)
    (hs : UniqueDiffOnLeaves s) (hB : B.RegularWithin (n+1) s x) :
    ∀ᶠ y in 𝓝[s] x, B.SmoothConfigWithin n z s y :=
  (h.A.eventually hs hB.adjointGaugeBundle).and (h.v.eventually (hB.positiveSpinors.of_le le_self_add))

theorem SmoothConfigAt.eventually (h : B.SmoothConfigAt n z x) (hB : B.RegularAt (n+1) x) :
    ∀ᶠ y in 𝓝 x, B.SmoothConfigAt n z y := by
  simpa only [nhdsWithin_univ, smoothConfigWithin_univ] using SmoothConfigWithin.eventually h uniqueDiffOnLeaves_univ hB

end mono

/-! ### Affine space -/

@[aos]
theorem SmoothConfigWithin.add (h : B.SmoothConfigWithin n z s x)
    (h' : B.configDifferences.SmoothSectionWithin n z' s x) :
    B.SmoothConfigWithin n (z + z') s x :=
  ⟨h.A.add h'.A, h.v.add h'.v⟩

@[aos]
theorem SmoothConfigWithin.sub (h : B.SmoothConfigWithin n z s x)
    (h' : B.SmoothConfigWithin n z' s x) :
    B.configDifferences.SmoothSectionWithin n (z - z') s x :=
  smoothSectionWithin_configDifferences_iff.mpr ⟨h.A.sub h'.A, h.v.sub h'.v⟩

@[aos]
theorem SmoothConfigWithin.of_sub (h : B.SmoothConfigWithin n z s x)
    (h' : B.configDifferences.SmoothSectionWithin n (z' - z) s x) :
    B.SmoothConfigWithin n z' s x := by
  simpa using h.add h'

@[aos]
theorem smoothConfigWithin_one_iff_smoothSectionWithin :
    (1 : Bundle X SpinGaugeGroup).SmoothConfigWithin n z s x ↔ (1 : Bundle X SpinGaugeGroup).configDifferences.SmoothSectionWithin n z s x := by
  rw [smoothSectionWithin_configDifferences_iff, SmoothConfigWithin, adjointGaugeBundle_one, smoothConnectionWithin_one_iff, gaugeAlgebraBundle_one]

@[aos]
theorem smoothConfigWithin_one_zero : (1 : Bundle X SpinGaugeGroup).SmoothConfigWithin n 0 s x :=
  smoothConfigWithin_one_iff_smoothSectionWithin.mpr smoothSectionWithin_zero

theorem configDifferences_one (ht : tangentBundle X = 1) :
    (1 : Bundle X SpinGaugeGroup).configDifferences = 1 := by
  simp [configDifferences, ht]

@[aos]
theorem smoothConfigWithin_one_iff (ht : tangentBundle X = 1) :
    (1 : Bundle X SpinGaugeGroup).SmoothConfigWithin n z s x ↔ SmoothWithin n z s x := by
  rw [smoothConfigWithin_one_iff_smoothSectionWithin, configDifferences_one ht, smoothSectionWithin_one]

end Yamabe.Manifolds.Bundle

end

end OAI
