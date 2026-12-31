module

public import OAI.NumberTheory.Langlands.Plaques.PlaqueDefs
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Algebra.MulAction

/-!
# Synthetic labels

Allow all limit patterns of labels, via Stone space of the large plaques.
Implementation: record all large plaque observations, then take closure.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Plaques

open Set Filter Topology

variable {J D : Type*} [Group J] [TopologicalSpace J] [MulAction Jᵐᵒᵖ D] (P : Plaques J D)

open Classical in
def profile (d : D) (s : P.large) : Bool := decide (d ∈ s.1)

def Stone := ↥(closure (range P.profile))

instance : TopologicalSpace P.Stone := by unfold Stone; infer_instance
instance : CompactSpace P.Stone := by
  exact isCompact_iff_compactSpace.mp (isClosed_closure (s := range P.profile)).isCompact

instance : T2Space P.Stone := inferInstanceAs (T2Space ↥(closure (range P.profile)))
instance : TotallyDisconnectedSpace P.Stone :=
  inferInstanceAs (TotallyDisconnectedSpace ↥(closure (range P.profile)))

def obs (x : P.Stone) : P.large → Bool := x.1

lemma inducing_obs : IsInducing P.obs := IsInducing.subtypeVal

def diagram (d : D) : P.Stone := ⟨P.profile d, subset_closure (mem_range_self _)⟩

lemma denseRange_diagram : DenseRange P.diagram := by
  intro x
  rw [P.inducing_obs.closure_eq_preimage_closure_image, ← range_comp]
  exact x.2

def extend (s : Set D) : Set P.Stone := closure (P.diagram '' s)

lemma extend_preimage_diagram {s : Set P.Stone} (hs : IsClopen s) :
    P.extend (P.diagram ⁻¹' s) = s := by
  unfold extend
  rw [image_preimage_eq_inter_range]
  refine le_antisymm (closure_minimal inter_subset_left hs.isClosed) ?_
  simpa [P.denseRange_diagram.closure_range] using
    hs.isOpen.inter_closure (t := range P.diagram)

lemma exists_lift {s : Set D} (hs : s ∈ P.large) :
    ∃ t : Set P.Stone, IsClopen t ∧ P.diagram ⁻¹' t = s := by
  exact ⟨_, (isClopen_discrete ({true} : Set Bool)).preimage
    ((continuous_apply ⟨s, hs⟩).comp P.inducing_obs.continuous), by
      ext d
      change (P.profile d _) = true ↔ _
      simp [profile]⟩

lemma clopen_extend {s : Set D} (hs : s ∈ P.large) : IsClopen (P.extend s) := by
  obtain ⟨t, ht, rfl⟩ := P.exists_lift hs
  rwa [P.extend_preimage_diagram ht]

lemma diagram_preimage_extend {s : Set D} (hs : s ∈ P.large) :
    P.diagram ⁻¹' P.extend s = s := by
  obtain ⟨t, ht, rfl⟩ := P.exists_lift hs
  rw [P.extend_preimage_diagram ht]

lemma diagram_preimage_mem {s : Set P.Stone} (hs : IsClopen s) :
    P.diagram ⁻¹' s ∈ P.large := by
  have separate (x y : P.Stone) (ne : x ≠ y) :
      ∃ t : Set P.Stone, IsClopen t ∧ x ∈ t ∧ y ∉ t ∧ P.diagram ⁻¹' t ∈ P.large := by
    obtain ⟨i,h⟩ : ∃ i, P.obs x i ≠ P.obs y i :=
      not_forall.mp fun eq ↦ ne (Subtype.ext (funext eq))
    refine ⟨_, (isClopen_discrete {P.obs x i}).preimage
      ((continuous_apply i).comp P.inducing_obs.continuous), rfl, h.symm, ?_⟩
    change {d | P.profile d i = P.obs x i} ∈ P.large
    cases P.obs x i
    · simp [profile]; exact P.alg.compl_mem i.property
    · simp [profile]
  have nb (x : s) : ∃ t : Set P.Stone, IsOpen t ∧ x.val ∈ t ∧ t ⊆ s ∧ P.diagram ⁻¹' t ∈ P.large := by
    choose u hu hx hy hm using fun y : ↥(sᶜ) ↦ separate x y
      (fun e ↦ y.property (e ▸ x.property))
    obtain ⟨f,hf⟩ := hs.compl.isClosed.isCompact.elim_finite_subcover
      (fun y ↦ (u y)ᶜ) (fun y ↦ (hu y).compl.isOpen)
      (fun y h ↦ mem_iUnion.mpr ⟨⟨y,h⟩, hy _⟩)
    refine ⟨⋂ i ∈ f, u i, (isClopen_biInter_finset (fun i _ ↦ hu i)).isOpen,
      mem_iInter₂.mpr (fun i _ ↦ hx i), ?_, ?_⟩
    · intro z hz
      by_contra e
      obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp (hf e)
      exact h (mem_iInter₂.mp hz i hi)
    · simp only [preimage_iInter]
      exact P.alg.biInter_mem _ (fun i _ ↦ hm i)
  choose u hu hx hsub hm using nb
  obtain ⟨f,hf⟩ := hs.isClosed.isCompact.elim_finite_subcover u hu
    (fun x h ↦ mem_iUnion.mpr ⟨⟨x,h⟩, hx _⟩)
  rw [hf.antisymm (iUnion₂_subset fun i _ ↦ hsub i)]
  simp only [preimage_iUnion]
  exact P.alg.biUnion_mem _ (fun i _ ↦ hm i)

open MulOpposite

def index (j : Jᵐᵒᵖ) (s : P.large) : P.large :=
  ⟨_, P.trans s.property j.unop⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma profile_smul (d : D) (j : Jᵐᵒᵖ) :
    P.profile (j • d) = P.profile d ∘ P.index j := by
  ext s; simp [profile, index]

instance : SMul Jᵐᵒᵖ P.Stone where
  smul j x := ⟨P.obs x ∘ P.index j, by
    have h : MapsTo (fun f ↦ f ∘ P.index j) (range P.profile) (range P.profile) := by
      rintro _ ⟨d, rfl⟩
      exact ⟨_, P.profile_smul d j⟩
    exact h.closure (continuous_pi fun i ↦ continuous_apply _) x.2⟩

lemma obs_smul (x : P.Stone) (j : Jᵐᵒᵖ) :
    P.obs (j • x) = P.obs x ∘ P.index j := rfl

instance : MulAction Jᵐᵒᵖ P.Stone where
  one_smul x := by
    have h (i) : P.index 1 i = i := by ext; simp [index]
    exact Subtype.ext (show P.obs _ = _ from funext fun i ↦ by
      rw [P.obs_smul, Function.comp_apply, h]; rfl)
  mul_smul j k x := by
    have h (i) : P.index (j*k) i = P.index k (P.index j i) := by
      ext d
      change (j*k) • d ∈ i.1 ↔ j • k • d ∈ i.1
      rw [mul_smul]
    apply Subtype.ext
    change P.obs _ = P.obs _
    ext; simp [obs_smul, h]

lemma diagram_smul (d : D) (j : Jᵐᵒᵖ) : P.diagram (j • d) = j • P.diagram d :=
  Subtype.ext (P.profile_smul d j)

instance [IsTopologicalGroup J] : ContinuousSMul Jᵐᵒᵖ P.Stone where
  continuous_smul := by
    refine P.inducing_obs.continuous_iff.mpr (continuous_pi fun i ↦ ?_)
    rw [continuous_iff_continuousAt]
    rintro ⟨j,x⟩
    have c : Continuous (fun t : Jᵐᵒᵖ × P.Stone ↦ P.obs t.2 (P.index j i)) :=
      (continuous_apply _).comp (P.inducing_obs.continuous.comp continuous_snd)
    apply c.continuousAt.congr_of_eventuallyEq
    have ct : Tendsto (fun t : Jᵐᵒᵖ × P.Stone ↦ unop (t.1 * j⁻¹)) (𝓝 (j,x)) (𝓝 1) := by
      have : Continuous (fun t : Jᵐᵒᵖ × P.Stone ↦ unop (t.1 * j⁻¹)) := by fun_prop
      simpa using this.tendsto (j,x)
    filter_upwards [ct.eventually (P.smooth i.property)] with t h
    have eq : P.index t.1 i = P.index j i := by
      ext d
      change t.1 • d ∈ i.val ↔ j • d ∈ i.val
      nth_rw 2 [← h]
      rw [mem_preimage, op_unop, ← mul_smul, inv_mul_cancel_right]
    change P.obs _ _ = _
    rw [P.obs_smul, Function.comp_apply, eq]

end OAI.NumberTheory.Langlands.Plaques
