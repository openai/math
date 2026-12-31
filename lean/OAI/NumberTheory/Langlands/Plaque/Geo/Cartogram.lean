module

public import OAI.NumberTheory.Langlands.Plaque.Geo
import OAI.NumberTheory.Langlands.Plaque.Geo.GeoTransversal

/-!
# Framed small plaques

Finite disjoint unions of charted footprints. Coordinates matter:
the base label specifies the frame on the footprint, including through
translations by archimedean offsets. At a general label in the
footprint tube, the frame corresponds to a unique element of the
level subgroup.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Plaque.Geo

open Set

open MulOpposite

variable {J D H : Type} [MeasurableSpace J] [MeasurableSpace D] [MeasurableSpace H]
  [Group J] [TopologicalSpace H] [MulAction Jᵐᵒᵖ D]

/-- An atlas of disjoint, individually charted footprints.

Reads on the closure is to provide room; disjointness is only on the
masks themselves. Thus one can cover **exactly** an arbitrary small
plaque of this level, regardless of its boundary. -/
structure Cartogram (G : Geo J D H) (K : Subgroup J) where
  n : ℕ
  foot : Fin n → G.Foot
  reads (i) : (foot i).Reads K
  apart : Pairwise (fun i j => Disjoint ((foot i).tube K) ((foot j).tube K))

namespace Cartogram

open Topology.Langlands

variable {G : Geo J D H} {K : Subgroup J} (s : G.Cartogram K)

/-- Underlying level plaque. -/
def land : Set D :=
  ⋃ i, (s.foot i).tube K

/-- The footprints themselves without blurring. -/
def front : Set D :=
  ⋃ i, (s.foot i).trace

/-- Framed label with its coordinate. -/
def At (d : D) (j : J) : Prop :=
  j ∈ K ∧ ∃ x ∈ s.front, G.Blur (op j • x) d

/-- A frame field agrees with the coordinates on the plaque. -/
def Reads (r : D → J) : Prop :=
  ∀ d j, s.At d j → r d = j

lemma mem_front {x} : x ∈ s.front ↔
    ∃ i, ∃ g ∈ (s.foot i).mask, G.shift (s.foot i).base g = x := mem_iUnion

lemma at_iff {d j} : s.At d j ↔
    j ∈ K ∧ ∃ i, ∃ g ∈ (s.foot i).mask, ∃ v, G.view (s.foot i).base (g,j,v) = d := by
  constructor
  · rintro ⟨h, x, hx, v, rfl⟩
    obtain ⟨i,g,hg,rfl⟩ := s.mem_front.mp hx
    exact ⟨h,i,g,hg,v,rfl⟩
  · rintro ⟨h,i,g,hg,v,rfl⟩
    exact ⟨h,_,s.mem_front.mpr ⟨i,g,hg,rfl⟩,v,rfl⟩

lemma mem_land {d} : d ∈ s.land ↔ ∃ j, s.At d j := by
  rw [land, mem_iUnion]
  constructor
  · rintro ⟨i, ⟨g,j,v⟩, ⟨hg,hj,-⟩, rfl⟩
    exact ⟨j,s.at_iff.mpr ⟨hj,i,g,hg,v,rfl⟩⟩
  · rintro ⟨j,h⟩
    obtain ⟨hj,i,g,hg,v,rfl⟩ := s.at_iff.mp h
    exact ⟨i,(g,j,v),⟨hg,hj,trivial⟩,rfl⟩

variable {s} {d : D} {j : J}

lemma At.mem (h : s.At d j) : d ∈ s.land := s.mem_land.mpr ⟨j,h⟩

lemma At.unique (h : s.At d j) {j'} (h' : s.At d j') : j = j' := by
  obtain ⟨hj,i,g,hg,v,h⟩ := s.at_iff.mp h
  obtain ⟨hj',i',g',hg',v',h'⟩ := s.at_iff.mp h'
  have e : i = i' := by
    by_contra ne
    exact disjoint_left.mp (s.apart ne)
      ⟨(g,j,v),⟨hg,hj,trivial⟩,h⟩ ⟨(g',j',v'),⟨hg',hj',trivial⟩,h'⟩
  subst i'
  exact congrArg (fun t : G.Frame => t.2.1)
    (s.reads i (x₁ := (g,j,v)) (x₂ := (g',j',v'))
      ⟨subset_closure hg,hj,trivial⟩ ⟨subset_closure hg',hj',trivial⟩ (h.trans h'.symm))

open Classical in
/-- Coordinates, totalized off land. -/
def coord (s : G.Cartogram K) (d : D) : J :=
  if h : d ∈ s.land then (s.mem_land.mp h).choose else 1

lemma at_coord (h : d ∈ s.land) : s.At d (s.coord d) := by
  rw [coord,dite_eq_left h]
  exact (s.mem_land.mp h).choose_spec

lemma reads_coord (s : G.Cartogram K) : s.Reads s.coord :=
  fun _ _ h => (at_coord h.mem).unique h

lemma Reads.at_coord {r} (hr : s.Reads r) (h : d ∈ s.land) : r d = s.coord d :=
  hr _ _ (Cartogram.at_coord h)

/-- Subplaque respecting the framing. -/
def Sub (s t : G.Cartogram K) : Prop := s.front ⊆ t.front

lemma At.sub (h : s.At d j) {t} (i : s.Sub t) : t.At d j :=
  ⟨h.1, by obtain ⟨x,hx,e⟩ := h.2; exact ⟨x,i hx,e⟩⟩

lemma Sub.land {t} (i : s.Sub t) : s.land ⊆ t.land :=
  fun _ hd => ((at_coord hd).sub i).mem

lemma Reads.sub {r} (h : s.Reads r) {t : G.Cartogram K} (i : t.Sub s) : t.Reads r :=
  fun d j hd => h d j (hd.sub i)

/-- Exact displacement, respecting the framing. -/
def Slides (s t : G.Cartogram K) (g : H) : Prop :=
  MapsTo (G.shift · g) s.front t.front

variable [Group H] [TopologicalSpace J] [TopologicalSpace D] (ok : G.OK)
include ok

lemma at_front (h : d ∈ s.front) : s.At d 1 :=
  ⟨K.one_mem, d, h, 1, by rw [op_one,one_smul,ok.blur_one]⟩

lemma At.shift (h : s.At d j) {t} {g} (sft : s.Slides t g) : t.At (G.shift d g) j := by
  obtain ⟨hj,x,hx,v,rfl⟩ := h
  exact ⟨hj,_,sft hx,v,by rw [← ok.shift_smul,ok.blur_shift]⟩

lemma Slides.land {t} {g} (sft : s.Slides t g) : MapsTo (G.shift · g) s.land t.land :=
  fun _ hd => ((at_coord hd).shift ok sft).mem

lemma Slides.reads {t} {g} (sft : s.Slides t g) {r₁ r₂}
    (h₁ : s.Reads r₁) (h₂ : t.Reads r₂) (hd : d ∈ s.land) :
    r₁ d = r₂ (G.shift d g) :=
  (h₁ _ _ (at_coord hd)).trans (h₂ _ _ ((at_coord hd).shift ok sft)).symm

lemma At.smul (h : s.At d j) {k} (hk : k ∈ K) : s.At (op k • d) (j * k) := by
  obtain ⟨hj,x,hx,v,rfl⟩ := h
  exact ⟨K.mul_mem hj hk,x,hx,v,by rw [op_mul,mul_smul,ok.blur_smul]⟩

lemma At.blur (h : s.At d j) (v) : s.At (G.blur d v) j := by
  obtain ⟨hj,x,hx,w,rfl⟩ := h
  exact ⟨hj,x,hx,w*v,(ok.blur_blur _ _ _).symm⟩

lemma fixed_land (s : G.Cartogram K) : Plaques.Fixed K s.land := by
  intro j hj
  rw [land,preimage_iUnion]
  exact iUnion_congr (fun i => ok.fixed_tube (s.foot i) K j hj)

variable [IsTopologicalGroup J] [T2Space J] [LocallyCompactSpace J]
  [SecondCountableTopology J] [BorelSpace J]
  [T2Space D] [LocallyCompactSpace D] [SecondCountableTopology D] [BorelSpace D]
  [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
  [SecondCountableTopology H] [BorelSpace H]

set_option linter.unusedSectionVars false

lemma small_land (s : G.Cartogram K) (hK : IsCO K) : G.Small s.land := by
  suffices ∀ t : Finset (Fin s.n), G.Small (⋃ i ∈ t, (s.foot i).tube K) by
    simpa [land] using this Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty => simpa using (Small.empty (G := G))
  | @insert i _ _ ih => rw [Finset.set_biUnion_insert]; exact (ok.small_tube hK _).union ih

lemma exists_of_small [Nonempty D] (hK : IsCO K) {u : Set D}
    (hu : G.Small u) (fu : Plaques.Fixed K u) :
    ∃ s : G.Cartogram K, s.land = u := by
  obtain ⟨n,f,r,-,a,e,-⟩ := ok.finite_tubes hK hu fu (fun _ => univ) (fun _ => Filter.univ_mem)
  exact ⟨⟨n,f,r,a⟩, e⟩

end Cartogram


end OAI.NumberTheory.Langlands.Plaque.Geo
