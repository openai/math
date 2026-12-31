module

public import OAI.NumberTheory.Langlands.Reel.ConnectedPrint
import OAI.NumberTheory.Langlands.LieAlg.LieExp
import Mathlib.Topology.Algebra.ClopenNhdofOne
import OAI.NumberTheory.Langlands.LieInstance

/-!
# Shrink masks to obtain connected image

Global trace cover; pass to levels landing in the identity component
of that Lie quotient. The projected image of an open subgroup always
contains this component.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.Reel
open Set _root_.Filter Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]


variable (q : LieQuotient K)

omit [GalCompact K] in
private lemma open_cc : IsOpen (connectedComponent (1 : q.G)) := by
  apply (Subgroup.connectedComponentOfOne q.G).isOpen_of_mem_nhds (g := 1)
  change connectedComponent (1 : q.G) ∈ _
  have c : range LieAlg.exp ⊆ connectedComponent (1 : q.G) :=
    (isConnected_range LieAlg.continuous_exp).isPreconnected.subset_connectedComponent
      ⟨0,LieAlg.exp_zero⟩
  filter_upwards [LieAlg.eventually_exp_log] with x h
  exact c ⟨_,h⟩

private lemma connected_image (U : OpenSubgroup K)
    (s : ∀ g : U, q.proj g ∈ connectedComponent 1) :
    IsConnected (range (fun g : U => q.proj g)) := by
  have t : IsClopen (q.proj '' (U : Set K)) := by
    refine ⟨q.proj.continuous.isClosedMap _ U.isClosed,?_⟩
    apply q.isQuotientMap_proj.isOpen_preimage.mp
    apply ((U.toSubgroup.map q.proj.toMonoidHom).comap q.proj.toMonoidHom).isOpen_of_mem_nhds
    exact mem_of_superset (U.isOpen.mem_nhds U.one_mem) (fun _ h => ⟨_,h,rfl⟩)
  have eq : range (fun g : U => q.proj g) = connectedComponent 1 := by
    refine Subset.antisymm (range_subset_iff.mpr s) ?_
    intro x hx
    obtain ⟨g,hg,rfl⟩ := t.connectedComponent_subset
      ⟨1,U.one_mem,map_one _⟩ hx
    exact ⟨⟨g,hg⟩,rfl⟩
  rw [eq]; exact isConnected_connectedComponent


variable [ComponentArtin K]

lemma shrink_level : ∃ L : GField, ∀ S : OpenSubgroup (AbsGal ℚ), S ≤ L.U →
    IsConnected (range (fun g : galMask K S => q.proj g)) := by
  let B := q.proj ⁻¹' connectedComponent 1
  let π := GalCompact.gal K
  have o : IsOpen (π '' Bᶜ)ᶜ := (π.continuous.isClosedMap _
    (((open_cc q).preimage q.proj.continuous).isClosed_compl)).isOpen_compl
  have m : 1 ∈ (π '' Bᶜ)ᶜ := by
    rintro ⟨g,hg,r⟩
    have c : g ∈ π.toMonoidHom.ker := r
    rw [ComponentArtin.ker_eq] at c
    apply hg
    simpa [B] using q.proj.continuous.image_connectedComponent_subset (1 : K) ⟨g,c,rfl⟩
  obtain ⟨N,n⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o m
  refine ⟨GField.fixed N.toOpenSubgroup inferInstance,fun S h => connected_image q _ (fun g => ?_)⟩
  rw [GField.U_fixed] at h
  by_contra hg
  exact n (h g.property) ⟨_,hg,rfl⟩


lemma linked_shrink {S : OpenSubgroup (AbsGal ℚ)} {P : Param (galMask K S)}
    (s : P.Simple) :
    ∃ L : GField, ∀ T : OpenSubgroup (AbsGal ℚ), T ≤ L.U → ∀ h : T ≤ S,
      Linked (fun g : galMask K T => P.char ⟨g,h g.property⟩) := by
  obtain ⟨q,e⟩ := trace_frame s
  obtain ⟨L,t⟩ := shrink_level q
  refine ⟨L,fun T le h => ⟨q.G,inferInstance,inferInstance,fun g => q.proj g,
    q.proj.continuous.comp continuous_subtype_val,t T le,?_⟩⟩
  intro a b d
  change q.proj a = q.proj b at d
  dsimp only; apply e
  simp [d]

end OAI.NumberTheory.Langlands.Reel
