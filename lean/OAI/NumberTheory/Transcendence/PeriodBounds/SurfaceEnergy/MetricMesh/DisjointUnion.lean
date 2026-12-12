module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.Inclusions

/-!
# Disjoint unions, jointly bijective component embeddings
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.Mesh

open Set Filter Topology
open scoped NNReal

variable {ι κ : Type}

/-- Binary sum with tagged faces. (See also `stack`,
related when both index types agree.) -/
def sum (M : Mesh ι) (N : Mesh κ) : Mesh (ι ⊕ κ) where
  neg := Sum.elim M.neg N.neg
  twin
    | (.inl i,k) => Prod.map Sum.inl id (M.twin (i,k))
    | (.inr j,k) => Prod.map Sum.inr id (N.twin (j,k))
  rim := {e | Sum.elim (fun i => (i,e.2) ∈ M.rim)
    (fun j => (j,e.2) ∈ N.rim) e.1}
  invol := by
    rintro ⟨i|j,k⟩ <;> simp [Prod.map]
  fixed := by
    rintro ⟨i|j,k⟩ h
    · simp [M.fixed (show (i,k) ∈ M.rim from h)]
    · simp [N.fixed (show (j,k) ∈ N.rim from h)]

lemma neg_sum (M : Mesh ι) (N : Mesh κ) :
    (M.sum N).neg = Sum.elim M.neg N.neg := rfl

lemma component_inl (M : Mesh ι) (N : Mesh κ) :
    M.Component (M.sum N) Sum.inl where
  neg _ := rfl
  twin _ := rfl
  rim _ := Iff.rfl
  inj := Sum.inl_injective

lemma component_inr (M : Mesh ι) (N : Mesh κ) :
    N.Component (M.sum N) Sum.inr where
  neg _ := rfl
  twin _ := rfl
  rim _ := Iff.rfl
  inj := Sum.inr_injective

variable {M : Mesh ι} {N : Mesh κ}

lemma Closed.sum (hm : M.Closed) (hn : N.Closed) : (M.sum N).Closed := by
  apply eq_empty_of_forall_notMem
  rintro ⟨i|j,k⟩
  · exact hm.notMem (i,k)
  · exact hn.notMem (j,k)

lemma fits_sum {X : Type*} {f : ι ⊕ κ → ℂ → X} :
    (M.sum N).Fits f ↔ M.Fits (f ∘ Sum.inl) ∧ N.Fits (f ∘ Sum.inr) :=
  ⟨fun h => ⟨(component_inl M N).fits h,(component_inr M N).fits h⟩, by
    rintro ⟨hm,hn⟩ ⟨i|j,k⟩
    · exact fun he => @hm (i,k) he
    · exact fun he => @hn (j,k) he⟩

lemma Fits.sum {X : Type*} {f : ι → ℂ → X} {g : κ → ℂ → X}
    (hm : M.Fits f) (hn : N.Fits g) : (M.sum N).Fits (Sum.elim f g) :=
  fits_sum.mpr ⟨hm,hn⟩

/-! Component embeddings that jointly cover a surface exactly once. -/

section
variable {S T U : Type*} [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace U]
  {ν : Type} {P : Mesh ν}
  {p : ι → ℂ → S} {q : κ → ℂ → T} {r : ν → ℂ → U}
  {f : ι → ν} {g : κ → ν} {F : S → U} {G : T → U}

lemma Threads.bijective_sum (hp : M.Presents p) (hq : N.Presents q) (hr : P.Presents r)
    (hf : M.Component P f) (hg : N.Component P g)
    (hF : Threads f p r F) (hG : Threads g q r G)
    (h : Function.Bijective (Sum.elim f g)) :
    Function.Bijective (Sum.elim F G) := by
  refine ⟨(hF.injective hp hr hf).sumElim (hG.injective hq hr hg) ?_,?_⟩
  · intro x y e
    obtain ⟨j,z,hz,rfl⟩ := hq.surj y
    obtain ⟨i,hij,_⟩ := hF.lift hp hr hf.toLink x _ hz (e.trans (hG.eq j hz))
    exact (Sum.elim_injective.mp h.1).2.2 i j hij
  · intro x
    obtain ⟨i,z,hz,rfl⟩ := hr.surj x
    obtain ⟨j|k,rfl⟩ := h.2 i
    · exact ⟨Sum.inl _, hF.eq j hz⟩
    · exact ⟨Sum.inr _, hG.eq k hz⟩

lemma Threads.bijective_inl_inr {s : ι ⊕ κ → ℂ → U}
    (hp : M.Presents p) (hq : N.Presents q) (hs : (M.sum N).Presents s)
    (hF : Threads Sum.inl p s F) (hG : Threads Sum.inr q s G) :
    Function.Bijective (Sum.elim F G) :=
  hF.bijective_sum hp hq hs (component_inl M N) (component_inr M N) hG (by
    simpa using Function.bijective_id (α := ι ⊕ κ))

end

lemma bijective_sigma {I : Type*} {κ : I → Type}
    {S : I → Type*} [∀ i, TopologicalSpace (S i)]
    {T : Type*} [TopologicalSpace T]
    {N : ∀ i, Mesh (κ i)} {p : ∀ i, κ i → ℂ → S i} {q : ι → ℂ → T}
    {f : ∀ i, κ i → ι} {F : ∀ i, S i → T}
    (hp : ∀ i, (N i).Presents (p i)) (hq : M.Presents q)
    (hf : ∀ i, (N i).Component M (f i))
    (hF : ∀ i, Threads (f i) (p i) q (F i))
    (h : Function.Bijective (fun a : Sigma κ => f a.1 a.2)) :
    Function.Bijective (fun a : Sigma S => F a.1 a.2) := by
  constructor
  · rintro ⟨i,x⟩ ⟨j,y⟩ e
    obtain ⟨l,z,hz,rfl⟩ := (hp j).surj y
    obtain ⟨k,hkl,rfl⟩ := (hF i).lift (hp i) hq (hf i).toLink x _
      hz (e.trans ((hF j).eq l hz))
    exact congrArg (fun a : Sigma κ => (⟨a.1,p a.1 a.2 z⟩ : Sigma S))
      (show (⟨i,k⟩ : Sigma κ) = ⟨j,l⟩ from h.1 hkl)
  · intro x
    obtain ⟨k,z,hz,rfl⟩ := hq.surj x
    obtain ⟨⟨i,l⟩,rfl⟩ := h.2 k
    exact ⟨⟨i,_⟩,(hF i).eq l hz⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.Mesh
