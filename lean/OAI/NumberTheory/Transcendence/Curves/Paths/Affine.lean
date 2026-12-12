module

public import OAI.NumberTheory.Transcendence.Curves.Paths.Cuts
public import OAI.NumberTheory.Transcendence.Curves.Cover.Analytic
public import OAI.NumberTheory.Transcendence.Curves.ShrinkSpec
public import OAI.NumberTheory.Transcendence.Curves.Paths.VanishSpec
public import OAI.NumberTheory.Transcendence.Geo.Betti.Units
import OAI.NumberTheory.Transcendence.Curves.Paths.TopRealize

/-!
# Topology of smooth affine curves

Using shrinking and a slit partition, decompose complex points into a union of
two opens, each (like the intersection) a finite disjoint union of contractible
opens. Apply bipartite path calculation and Mayer–Vietoris for Betti cohomology.
-/

@[expose] public section
noncomputable section

open Set Function Topology

namespace OAI.NumberTheory.Transcendence.Curves
open Bipartite

theorem FreeCover.assemblyStep : FreeCover where
  basis_card {k} _ {L} A ι _ := by
    have m x := (A.proj ι x).property
    have op := (L.poles ι).finite_toSet.isClosed.isOpen_compl
    refine rank_cover (f:=A.z) _ ((A.isLocalHomeomorph_z ι).continuous) m
      (.of_isCoveringMap_subtype op m (A.isCoveringMap ι))
      (fun z _ => A.finite_fiber ι z) _ ?_
    intro z hz
    change Nat.card (A.Fiber ι z) = _
    rw [Nat.card_eq_fintype_card]
    exact A.card_fiber (mt (L.mem_poles ..).mpr hz)

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

theorem Projection.covering_over (P : Projection k A) (σ : k →+* ℂ) :
    IsCoveringMapOn (P.z (ι:=σ)) (U (P.L.poles σ)) := by
  let e := (Sol.isOpenEmbedding_restrict_away P.B P.s).toIsEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (P.range_restrict σ))
  have op : IsOpen (U (P.L.poles σ)) := (P.L.poles σ).finite_toSet.isClosed.isOpen_compl
  refine .of_isCoveringMap_restrictPreimage _ op (op.preimage (P.isProperMap σ).continuous)
    ((IsCoveringMap.comp_homeomorph_iff e).mp ?_)
  convert P.B.isCoveringMap σ using 1
  funext y
  exact Subtype.ext (P.z_restrict y)

open Analytic in
theorem Bipartite.smooth_split [SmoothCurve k A] [CurveTopo] [Shrinking] (σ : k →+* ℂ) :
    ∃ (U V : Set (Sol σ A)) (L R E : Type), Finite L ∧ Finite R ∧ Finite E ∧
      Nonempty (Split U V L R E) := by
  have : CManifold (Sol σ A) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨e, he⟩ := CurveTopo.chart x
    exact ⟨_, (e.hasDim_iff he).mp (hasDim_cdim _)⟩
  have := CManifold.slc (Sol σ A)
  have := σ.charZero
  obtain ⟨P, -⟩ := Shrinking.projection k A ∅
  have pr := P.isProperMap σ
  exact split_ramified (P.L.poles σ) pr.continuous pr.isClosedMap P.finite_fiber (P.covering_over σ)

theorem FreeCurve.assemblyStep [CurveTopo] [Shrinking] : FreeCurve where
  exists_basis A _ _ _ _ σ _ := by
    obtain ⟨_, _, _, _, _, _, _, _, ⟨D⟩⟩ := smooth_split (A:=A) σ
    obtain ⟨α, h, b, -⟩ := D.rank
    exact ⟨α, h, b⟩

namespace Bipartite

open Betti

variable {X L R E : Type} [TopologicalSpace X] [Finite L] [Finite R] [Finite E] {U V : Set X}

theorem Parts.smallMV (P : Parts U L) : SmallMV U 0 := by
  classical
  have h (s : Finset L) : SmallMV ↥(⋃ i ∈ s, P.part i) 0 := by
    induction s using Finset.induction_on with
    | empty =>
      rw [show (⋃ i ∈ (∅ : Finset L), P.part i) = ∅ by simp]
      exact .empty
    | @insert a s ha ih =>
      have := P.contractible a
      rw [Finset.set_biUnion_insert]
      refine .union (P.open_part a)
        (isOpen_iUnion fun i => isOpen_iUnion fun _ => P.open_part i)
        .contractible ih ?_
      have : IsEmpty ↥(P.part a ∩ ⋃ i ∈ s, P.part i) := by
        refine ⟨?_⟩
        rintro ⟨x, hx, h⟩
        obtain ⟨i, hi, m⟩ := mem_iUnion₂.mp h
        exact ha (P.unique m hx ▸ hi)
      exact .empty
  let := Fintype.ofFinite L
  have := h Finset.univ
  rwa [show (⋃ i ∈ Finset.univ, P.part i) = U by simpa using P.union] at this

theorem Split.smallMV (D : Split U V L R E) : SmallMV X 1 :=
  .cover D.left.isOpen D.right.isOpen (eq_univ_of_forall D.cover)
    (D.left.smallMV.mono zero_le_one)
    (D.right.smallMV.mono zero_le_one)
    (D.band.smallMV.mono (by simp))

end Bipartite

theorem CurveVanish.assemblyStep [CurveTopo] [Shrinking] : CurveVanish where
  cohom s A _ _ _ R _ _ hi := by
    obtain ⟨_, _, _, _, _, _, _, _, ⟨D⟩⟩ := smooth_split (A:=A) s
    exact D.smallMV.vanishing R _ hi

end OAI.NumberTheory.Transcendence.Curves
