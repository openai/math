module

public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Separation.Profinite

/-!
# An origin for a free compact action on a profinite space

Given a jointly continuous free action, construct a closed transversal.
We need first countability at the group unit; we don't need any countability
hypothesis on the space.

Used to choose a compass on arbitrary synthetic labels.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.FrameOrigin

open Set

open Filter Topology

variable {G X : Type*}
  [TopologicalSpace G] [CompactSpace G] [Group G]
  [TopologicalSpace X] [CompactSpace X] [T2Space X]

private def Span (m : X → G → X) (s : Set X) :=
  {x | ∃ g, m x g ∈ s}

private def Slice (m : X → G → X) (s : Set X) :=
  IsClopen s ∧ ∀ x, x ∈ Span m s

variable {m : X → G → X}
  (gmul : ∀ x g h, m (m x g) h = m x (g*h))
  (gc : Continuous (Function.uncurry m))

omit [Group G] in
include gc in
private lemma clopen_span {s : Set X} (hs : IsClopen s) :
    IsClopen (Span m s) := by
  constructor
  · rw [show Span m s = Prod.fst '' ((Function.uncurry m) ⁻¹' s) by ext; simp [Span]]
    exact continuous_fst.isClosedMap _ (hs.isClosed.preimage gc)
  · rw [show Span m s = ⋃ g, (m · g) ⁻¹' s by ext; simp [Span]]
    exact isOpen_iUnion fun _ => hs.isOpen.preimage
      (gc.comp (continuous_id.prodMk continuous_const))

include gmul gc in
private lemma slice_two {u s : Set X} (hu : IsClopen u) (hs : Slice m s) :
    Slice m ((s ∩ u) ∪ (s \ Span m (s ∩ u))) := by
  refine ⟨(hs.1.inter hu).union (hs.1.diff (clopen_span gc (hs.1.inter hu))), ?_⟩
  intro x
  obtain ⟨g, hg⟩ := hs.2 x
  by_cases h : m x g ∈ Span m (s ∩ u)
  · obtain ⟨k, hk⟩ := h
    exact ⟨g*k, Or.inl (gmul x g k ▸ hk)⟩
  · exact ⟨g, Or.inr ⟨hg,h⟩⟩

variable [TotallyDisconnectedSpace X]
  (free : ∀ x g, m x g = x → g = 1)

include gmul gc free

/-- Thin a slice so that we omit one of each of a compact family of incidences. -/
private lemma thin {K : Set G} (hK : IsCompact K) (h1 : 1 ∉ K) :
    ∀ s, Slice m s → ∃ t ⊆ s, Slice m t ∧ ∀ z ∈ (univ : Set X) ×ˢ K,
      z.1 ∈ t → m z.1 z.2 ∉ t := by
  refine (isCompact_univ.prod hK).induction_on ?_ ?_ ?_ ?_
  · exact fun s hs => ⟨s,Subset.rfl,hs, fun _ hz => hz.elim⟩
  · intro _ _ i H s hs
    obtain ⟨t,ht,v,k⟩ := H s hs
    exact ⟨t,ht,v, fun z hz => k z (i hz)⟩
  · intro _ _ H H' s hs
    obtain ⟨t,i,v,k⟩ := H s hs
    obtain ⟨t',j,w,l⟩ := H' t v
    exact ⟨t',j.trans i,w, fun z hz h h' =>
      hz.elim (fun he => k z he (j h) (j h')) (fun he => l z he h h')⟩
  · rintro ⟨x,g⟩ ⟨-,hg⟩
    have mne : m x g ∈ ({x}ᶜ : Set X) := fun e => h1 (free x g e ▸ hg)
    obtain ⟨u,hu,mu,v⟩ := isTopologicalBasis_isClopen.mem_nhds_iff.mp
      (isClosed_singleton.isOpen_compl.mem_nhds mne)
    change IsClopen u at hu
    refine ⟨Prod.fst ⁻¹' uᶜ ∩ Function.uncurry m ⁻¹' u,
      mem_nhdsWithin_of_mem_nhds
        (((hu.compl.preimage continuous_fst).inter (hu.preimage gc)).isOpen.mem_nhds
          ⟨fun h => v h rfl,mu⟩), ?_⟩
    intro s hs
    refine ⟨_, union_subset inter_subset_left sdiff_subset,
      slice_two gmul gc hu hs, ?_⟩
    rintro z ⟨h,h'⟩ k k'
    rcases k with k|k
    · exact h k.2
    · exact k.2 ⟨z.2,k'.elim (·.1) (·.1),h'⟩

variable [T2Space G] [FirstCountableTopology G]

private lemma exists_transversal :
    ∃ s : Set X, IsClosed s ∧ ∀ x, ∃! g, m x g ∈ s := by
  obtain ⟨u,hu,v⟩ := (nhds_basis_opens (1 : G)).exists_antitone_subbasis
  let T := {s : Set X // Slice m s}
  have step (n : ℕ) (s : T) : ∃ t : T, t.val ⊆ s.val ∧
      ∀ x g, x ∈ t.val → m x g ∈ t.val → g ∈ u n := by
    obtain ⟨t,i,h,k⟩ := thin gmul gc free
      (hu n).2.isClosed_compl.isCompact (not_not.mpr (hu n).1) s.val s.property
    exact ⟨⟨t,h⟩,i, fun x g a b => by
      by_contra hg
      exact k (x,g) ⟨trivial,hg⟩ a b⟩
  choose f hf nf using step
  let init : T := ⟨univ,isClopen_univ, fun _ => ⟨1,trivial⟩⟩
  let tt : ℕ → T := Nat.rec init f
  let t (n) := (tt n).val
  have tc (n) : IsClosed (t n) := (tt n).property.1.isClosed
  refine ⟨⋂ n, t n, isClosed_iInter tc, fun x => ?_⟩
  have closed (n) : IsClosed (m x ⁻¹' t n) :=
    (tc n).preimage (gc.comp (continuous_const.prodMk continuous_id))
  obtain ⟨g,hg⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n => m x ⁻¹' t n)
      (fun n => preimage_mono (hf n (tt n))) (fun n => (tt n).property.2 x)
      (closed 0).isCompact closed
  rw [← preimage_iInter] at hg
  refine ⟨g,hg, fun h hh => ?_⟩
  by_contra ne
  have hne : 1 ∈ ({g⁻¹*h}ᶜ : Set G) := by simpa [eq_comm, inv_mul_eq_one] using ne
  obtain ⟨n,sub⟩ := v.mem_iff.mp (isClosed_singleton.isOpen_compl.mem_nhds hne)
  have hh' : m x h ∈ t (n+1) := mem_iInter.mp hh (n+1)
  rw [← mul_inv_cancel_left g h, ← gmul] at hh'
  exact sub (nf n (tt n) (m x g) (g⁻¹*h)
    (show _ ∈ t (n+1) from mem_iInter.mp hg (n+1)) hh') rfl

variable [IsTopologicalGroup G]

/-- Origin coordinate on free compact orbits. -/
theorem coordinate :
    ∃ f : X → G, Continuous f ∧ ∀ x g, f (m x g) = f x * g := by
  obtain ⟨s,hs,h⟩ := exists_transversal gmul gc free
  choose f hf hu using h
  refine ⟨fun x => (f x)⁻¹, ?_, ?_⟩
  · suffices Continuous f from this.inv
    refine continuous_iff_isClosed.mpr fun t ht => ?_
    have e : f ⁻¹' t = Prod.fst '' (Function.uncurry m ⁻¹' s ∩ Prod.snd ⁻¹' t) := by
      ext x
      refine ⟨fun a => ⟨(x,f x),⟨hf x,a⟩,rfl⟩,?_⟩
      rintro ⟨⟨x,g⟩, ⟨a,b⟩, rfl⟩
      change f x ∈ t
      rwa [← hu x g a]
    rw [e]
    exact continuous_fst.isClosedMap _ ((hs.preimage gc).inter (ht.preimage continuous_snd))
  · intro x g
    dsimp only at hf hu ⊢
    have eq := hu x (g*f (m x g)) (gmul .. ▸ hf (m x g))
    rw [← eq, mul_inv_rev, inv_mul_cancel_right]

end OAI.NumberTheory.Langlands.LatticeModifications.FrameOrigin
