module

public import OAI.NumberTheory.Transcendence.Geo.Betti.Simplex
public import OAI.NumberTheory.Transcendence.Geo.SA.Points
public import OAI.NumberTheory.Transcendence.Geo.Betti.Test
public import OAI.NumberTheory.Transcendence.Geo.Betti.Spaces

/-! # Topology of semialgebraic spaces

`SATopology` is a proof assembly node: every semialgebraic space has
a finite semialgebraic good cover, and a semialgebraic subset has the
homotopy type of an open neighborhood.

In particular semialgebraic spaces are regular spaces of finite type for
Betti cohomology. One may even restrict to semialgebraic singular simplices,
since these define a good test family.
-/

@[expose] public section

noncomputable section

open Topology TopologicalSpace Set

namespace OAI.NumberTheory.Transcendence.Geo

open Betti

/-- Semialgebraic contractibility. -/
def SA.Contractible (k : Set ℝ) (X : Type) [SACoord X] [TopologicalSpace X] : Prop :=
  ∃ (x : X) (F : unitInterval × X → X),
    SA.Const k x ∧ SA k F ∧ Continuous F ∧ (∀ y, F (0,y) = y) ∧ (∀ y, F (1,y) = x)

/-- A semialgebraic good cover. -/
structure SA.GoodCover (k : Set ℝ) {X ι : Type} [SACoord X] [TopologicalSpace X]
    (U : ι → Set X) : Prop where
  cover : ∀ x, ∃ i, x ∈ U i
  isOpen : ∀ i, IsOpen (U i)
  sa : ∀ i, SA k (fun x => x ∈ U i)
  good : ∀ s : Finset ι, s.Nonempty → (⋂ i ∈ s, U i).Nonempty →
    SA.Contractible k (⋂ i ∈ s, U i : Set X)


/-- Node for topological structure of semialgebraic spaces. -/
class SATopology : Prop where
  exists_good_cover (k : Set ℝ) (X : Type) [SACoord X] [TopologicalSpace X] [SASpace k X] :
    ∃ (n : ℕ) (U : Fin n → Set X), SA.GoodCover k U
  neighborhood {k : Set ℝ} {X : Type} [SACoord X] [TopologicalSpace X] [SASpace k X]
    {s : Set X} (hs : SA k (fun x => x ∈ s)) :
    ∃ (t : Set X) (h : s ⊆ t), IsOpen t ∧ SA k (fun x => x ∈ t) ∧
      ∃ e : ContinuousMap.HomotopyEquiv s t, ⇑e = Set.inclusion h

variable {k : Set ℝ} {X Y : Type} [SACoord X] [TopologicalSpace X]
    [SACoord Y] [TopologicalSpace Y]

namespace SA

lemma Contractible.space (h : Contractible k X) : ContractibleSpace X := by
  obtain ⟨x,F,_,_,hc,h0,h1⟩ := h
  exact (contractible_iff_id_nullhomotopic _).mpr ⟨x,⟨⟨⟨F,hc⟩,h0,h1⟩⟩⟩

lemma Contractible.homeo (h : Contractible k X) (e : X ≃ₜ Y)
    (he : SA k e) (he' : SA k e.symm) : Contractible k Y := by
  obtain ⟨x,F,hx,hF,hc,h0,h1⟩ := h
  exact ⟨e x, (fun z => e (F (z.1,e.symm z.2))), by sadef, by sadef, by fun_prop,
    fun y => by simp only [h0,e.apply_symm_apply], fun y => by simp only [h1]⟩

variable {ι : Type} {U : ι → Set X}

lemma GoodCover.contractible (h : GoodCover k U) (i : ι)
    (hne : (U i).Nonempty) : Contractible k (U i) := by
  have := h.good {i} (Finset.singleton_nonempty i)
  rw [show (⋂ j ∈ ({i} : Finset ι), U j) = U i by simp] at this
  exact this hne

lemma GoodCover.mvFinite [Finite ι] (h : GoodCover k U) : MVFinite X :=
  MVFinite.of_good_cover U h.isOpen h.cover fun s hs hne => (h.good s hs hne).space

lemma contractible_basis [SATopology] (k : Set ℝ) [SASpace k X]
    {x : X} {V : Set X} (hV : V ∈ 𝓝 x) :
    ∃ W : Set X, x ∈ W ∧ W ⊆ V ∧ IsOpen W ∧ SA k (fun x => x ∈ W) ∧
      Contractible k W := by
  obtain ⟨s,hx,hVs,ho,hs⟩ := exists_open k hV
  have := SASpace.subtype hs
  obtain ⟨n,U,h⟩ := SATopology.exists_good_cover k s
  obtain ⟨i,hx'⟩ := h.cover ⟨x,hx⟩
  refine ⟨Subtype.val '' U i, ⟨_,hx',rfl⟩, image_subset_iff.mpr (fun y _ => hVs y.property),
    ho.isOpenMap_subtype_val _ (h.isOpen i), ?_, ?_⟩
  · have := h.sa i
    change SA k (fun z => ∃ y ∈ U i, y.val = z)
    sadef
  · exact (h.contractible i ⟨_,hx'⟩).homeo (IsEmbedding.subtypeVal.homeomorphImage _)
      (subtype_iff.mpr self.val.val)
      (subtype_iff.mpr (subtype_iff.mpr (self.val.congr fun y =>
        (congrArg Subtype.val ((IsEmbedding.subtypeVal.homeomorphImage _).apply_symm_apply y)).symm)))

end SA

namespace SASpace

variable (k X) [SASpace k X]

include k

lemma metrizable : MetrizableSpace X := by
  obtain ⟨_,_,_,e⟩ := exists_embedding k X
  exact e.metrizableSpace

lemma bettiRegular [SATopology] : BettiRegular X := by
  have := metrizable k X
  apply BettiRegular.of_basis
  intro x V hV
  obtain ⟨W,hx,h,ho,_,hc⟩ := SA.contractible_basis k hV
  exact ⟨W,ho.mem_nhds hx,h,hc.space⟩

lemma mvFinite [SATopology] : MVFinite X := by
  obtain ⟨_,_,h⟩ := SATopology.exists_good_cover k X
  exact h.mvFinite

end SASpace

namespace SA

/-! ## Semialgebraic singular simplices -/

@[sadef] lemma stdSimplex_mem {ι : Type*} [Fintype ι] :
    SA k (fun x => x ∈ barycentricSimplex ι) := by
  change SA k (fun x : ι → ℝ => (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1)
  sadef

instance {ι : Type*} [Fintype ι] : SASpace k (barycentricSimplex ι) :=
  SASpace.subtype stdSimplex_mem

instance : SASpace k unitInterval :=
  SASpace.subtype (p := fun x : ℝ => x ∈ Icc 0 1) (by sadef)

variable {n m : ℕ}

lemma of_ratPt {x : simplex n} (h : RatPt x) : Const k x := by
  refine subtype_iff.mpr (pi fun i => ?_)
  obtain ⟨r,e⟩ := h i
  exact (ratCast r).congr fun _ => e

@[sadef] lemma vertex_sa (i : Fin (n+1)) : Const k (vertex i) :=
  of_ratPt (ratPt_vertex i)

@[sadef] lemma blend_sa {Z : Type*} [SACoord Z]
    {v : Z → Fin (n+1) → simplex m} {x : Z → simplex n}
    (hv : SA k v) (hx : SA k x) : SA k (fun z => blend (v z) (x z)) := by
  rw [subtype_iff]
  simp only [blend_val]
  sadef

@[sadef] lemma simplexMap_sa (f : Fin (n+1) → Fin (m+1)) : SA k (simplexMap f) := by
  rw [simplexMap_eq_blend]
  sadef

@[sadef] lemma face_sa (i : Fin (n+2)) : SA k (face i) :=
  simplexMap_sa _

@[sadef] lemma clock_sa (f : Fin (n+1) → Fin 2) : SA k (clock f) := by
  rw [subtype_iff]
  simp only [clock_real]
  sadef


def pred (k : Set ℝ) (X : Type) [SACoord X] [TopologicalSpace X] : Test.Pred X where
  Ok s := SA k s
  op h θ := h.comp (simplexMap_sa θ)

/-- Semialgebraic singular simplices. -/
abbrev test (k : Set ℝ) (X : Type) [SACoord X] [TopologicalSpace X] : Test :=
  (pred k X).test

open CategoryTheory

/-- Morphism of SA tests. -/
@[implicit_reducible]
def testHom (f : C(X, Y)) (h : SA k f) : test k X ⟶ test k Y :=
  Test.Pred.hom _ _ f (fun _ _ hs => h.comp hs)

lemma ok_test {s : C(simplex n, X)} : (test k X).OK s ↔ SA k s :=
  Test.Pred.ok_test ..

lemma ok_test_sub {U : Set X} {s : C(simplex n, U)} :
    ((test k X).sub U).OK s ↔ SA k s :=
  (Test.ok_sub s).trans (ok_test.trans subtype_iff.symm)

lemma has_test {x : X} : (test k X).Has x ↔ Const k x :=
  ok_test.trans ⟨fun h => h.comp (vertex_sa 0), const⟩

lemma subdivides : (test k X).Subdivides :=
  fun _ _ _ h _ hv => ok_test.mpr <|
    (ok_test.mp h).comp (blend_sa (pi (fun i => const (of_ratPt (hv i)))) self)

lemma prism {F : C(unitInterval × X, Y)} (h : SA k F) :
    (test k X).Prism (test k Y) F := by
  intro n s hs b
  let s' : C(simplex n, X) := s
  have hs' : SA k s' := (ok_test (s := s')).mp hs
  exact (ok_test (s := F.comp ((clock b).prodMk s'))).mpr
    (h.comp ((clock_sa b).prod_mk hs'))


lemma prism_sub {U : Set X} {V : Set Y} {F : C(unitInterval × U, V)} (h : SA k F) :
    ((test k X).sub U).Prism ((test k Y).sub V) F := by
  intro n s hs b
  let s' : C(simplex n, U) := s
  have hs' : SA k s' := (ok_test_sub (s := s')).mp hs
  exact (ok_test_sub (s := F.comp ((clock b).prodMk s'))).mpr
    (h.comp ((clock_sa b).prod_mk hs'))

lemma contracts {U V : Set X} (h : V ⊆ U) (hv : Contractible k V) :
    (test k X).Contracts V U := by
  obtain ⟨x,F,hx,hF,hc,h0,h1⟩ := hv
  exact ⟨h, Set.inclusion h x, ⟨Set.inclusion h ∘ F,(continuous_inclusion h).comp hc⟩,
    has_test.mpr hx.val, fun y => congrArg Subtype.val (h0 y),
    fun y => congrArg (Set.inclusion h) (h1 y), prism_sub (subtype_iff.mpr hF.val)⟩

theorem test_good [SATopology] (k : Set ℝ) (X : Type) [SACoord X] [TopologicalSpace X]
    [SASpace k X] : (test k X).Good where
  metrizable := SASpace.metrizable k X
  local_test := by
    intro x U hU hx
    obtain ⟨V,hx,h,ho,_,hc⟩ := contractible_basis (X := X) k (hU.mem_nhds hx)
    exact ⟨V,ho,hx,contracts h hc⟩
  subdivides := subdivides

end SA
end OAI.NumberTheory.Transcendence.Geo
