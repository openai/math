module

public import OAI.Yamabe.Manifolds.Bundle.VectorSections
public import OAI.Yamabe.Manifolds.SmoothBumps

namespace OAI

/-!
# Globalizing section germs
-/

public section
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 8

open Filter Topology Set
open scoped Yamabe.NormedInstances

namespace Yamabe.Manifolds

variable {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {X : Type*} [TopologicalSpace X] [Space X]
variable {n : ℕ∞} {s : Set X} {x : X}

namespace Bundle

variable {P : VectorBundle X E} {f : X → E}

/-- Multiply by a function smooth within the set, when the section is known smooth
on the support (within the set). -/
theorem smoothSectionOn_smul_of_tsupport {b : X → ℝ} (hb : SmoothOn n b s)
    (hf : ∀ y ∈ s, y ∈ tsupport b → P.SmoothSectionWithin n f s y) :
    P.SmoothSectionOn n (fun y => b y • f y) s := by
  intro y hy
  by_cases he : y ∈ tsupport b
  · exact (hf y hy he).smul (hb y hy)
  · refine smoothSectionWithin_zero.congr_of_eventuallyEq_of_mem ?_ hy
    filter_upwards [(notMem_tsupport_iff_eventuallyEq.mp he).filter_mono nhdsWithin_le_nhds]
      with z hz
    rw [show b z = 0 from hz, zero_smul]

theorem smoothSection_smul_of_tsupport {b : X → ℝ} (hb : Smooth n b)
    (hf : ∀ y ∈ tsupport b, P.SmoothSectionAt n f y) :
    P.SmoothSection n (fun y => b y • f y) :=
  fun y => smoothSectionOn_smul_of_tsupport hb.smoothOn (fun z _ => hf z) y (mem_univ _)

variable [HasSmoothBumps n X] {u : Set X}

theorem SmoothSectionWithin.exists_smoothSectionOn_cutoff (hf : P.SmoothSectionWithin n f s x)
    (hP : P.RegularWithin n s x) (hu : u ∈ 𝓝 x) :
    ∃ g, P.SmoothSectionOn n g s ∧ g =ᶠ[𝓝 x] f ∧ tsupport g ⊆ u := by
  obtain ⟨r,hr,hs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hf.eventually hP)
  obtain ⟨b,hb,hbu,he,_⟩ := HasSmoothBumps.bump (n := n) (inter_mem hu hr)
  refine ⟨_, smoothSectionOn_smul_of_tsupport hb.smoothOn (fun y hy hyb => hs ⟨(hbu hyb).2,hy⟩), ?_, ?_⟩
  · filter_upwards [he] with y hy
    rw [hy, one_smul]
  · exact (tsupport_smul_subset_left b f).trans (hbu.trans inter_subset_left)

theorem SmoothSectionAt.exists_smoothSection (hf : P.SmoothSectionAt n f x)
    (hP : P.RegularAt n x) (hu : u ∈ 𝓝 x) :
    ∃ g, P.SmoothSection n g ∧ g =ᶠ[𝓝 x] f ∧ tsupport g ⊆ u := by
  obtain ⟨g,hg,h⟩ := SmoothSectionWithin.exists_smoothSectionOn_cutoff hf hP hu
  exact ⟨g, fun y => hg y (mem_univ _), h⟩

theorem RegularWithin.exists_smoothSectionOn_eq (hP : P.RegularWithin n s x) (v : E) (hu : u ∈ 𝓝 x) :
    ∃ g, P.SmoothSectionOn n g s ∧ g x = v ∧ tsupport g ⊆ u := by
  have hf : P.SmoothSectionWithin n (fun y => P.frame x y v) s x := smoothSectionWithin_frame_apply smoothWithin_const
  obtain ⟨g,hg,he,hs⟩ := hf.exists_smoothSectionOn_cutoff hP hu
  refine ⟨g, hg, he.self_of_nhds.trans ?_, hs⟩
  change P.frame x x v = v
  rw [hP.1]; rfl

theorem RegularAt.exists_smoothSection_eq (hP : P.RegularAt n x) (v : E) (hu : u ∈ 𝓝 x) :
    ∃ g, P.SmoothSection n g ∧ g x = v ∧ tsupport g ⊆ u := by
  obtain ⟨g,hg,h⟩ := RegularWithin.exists_smoothSectionOn_eq hP v hu
  exact ⟨g, fun y => hg y (mem_univ _), h⟩

theorem Regular.exists_smoothSection_eq (hP : P.Regular n) (x : X) (v : E) :
    ∃ g, P.SmoothSection n g ∧ g x = v := by
  obtain ⟨g,hg,he,_⟩ := (hP x).exists_smoothSection_eq v univ_mem
  exact ⟨g,hg,he⟩

end Bundle

end Yamabe.Manifolds

end

end

end OAI
