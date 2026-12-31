module

public import OAI.NumberTheory.Langlands.Hyper.Columns
public import OAI.NumberTheory.Langlands.FundamentalCurve.Principal

/-!
# Racks and columns

A directed system of closed tests on column sets, with a prime on the
top one, gives the column-points diagram used for cohomology.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup

open CategoryTheory FundamentalCurve Sites

variable {k : Type} [CommRing k] {D : Display k}

/-- Sets of columns. -/
abbrev Sect := {s : Set ℕ // s.Nonempty}

def Sect.total := (⟨Set.univ,Set.univ_nonempty⟩ : Sect)

lemma Sect.le_all (S : Sect) : S ≤ Sect.total := Set.subset_univ _

/-- Diagram of closed tests. -/
structure Rack (D : Display k) where
  box : Sect → D.Test
  go {S T} : S ≤ T → (box T ⟶ box S)
  id S : go (le_refl S) = 𝟙 _
  comp {S T U} (h : S ≤ T) (h' : T ≤ U) : go h' ≫ go h = go (h.trans h')
  closed S : FppfClosed (box S).base.unop

namespace Rack
variable (C : Rack D)

/-- Full test. -/
abbrev whole := C.box Sect.total

/-- Reduction. -/
abbrev proj (S : Sect) : C.whole ⟶ C.box S := C.go S.le_all

variable (ξ : C.whole.base.space)

def point (S) := spaceMap (baseMap (C.proj S)) ξ

lemma point_go {S T} (h : S ≤ T) :
    spaceMap (baseMap (C.go h)) (C.point ξ T) = C.point ξ S := by
  unfold point proj
  rw [← C.comp h T.le_all]
  simp

lemma point_all : C.point ξ Sect.total = ξ := by simp [point,proj,C.id]


/-- Principal neighborhood. -/
structure Seat where
  S : Sect
  X : D.Test
  f : X ⟶ C.box S
  cart : Cartesian f
  a : (C.box S).base.unop
  principal : IsPrincipal (baseMap f) a
  good : a ∉ (C.point ξ S).asIdeal

def start (S : Sect) : C.Seat ξ :=
  ⟨S,C.box S,𝟙 _,Cartesian.id _,1,by simpa using principal_id_one _,
    Ideal.IsPrime.one_notMem inferInstance⟩

variable {C ξ}

instance : Preorder (C.Seat ξ) where
  le i j := ∃ h : i.S ≤ j.S, ∃ e, e ≫ i.f = j.f ≫ C.go h
  le_refl i := ⟨le_rfl,𝟙 _,by simp [C.id]⟩
  le_trans := by
    rintro i j l ⟨h,e,he⟩ ⟨h',e',he'⟩
    exact ⟨h.trans h',e' ≫ e,by rw [Category.assoc,he,← Category.assoc,he',Category.assoc,C.comp]⟩

variable {i j l : C.Seat ξ}

lemma less (h : i ≤ j) : i.S ≤ j.S := h.choose

lemma exists_edge (h : i ≤ j) : ∃ e, e ≫ i.f = j.f ≫ C.go (less h) := h.choose_spec

/-- Arrow. -/
def edge (h : i ≤ j) : j.X ⟶ i.X := (exists_edge h).choose

lemma edge_f (h : i ≤ j) : edge h ≫ i.f = j.f ≫ C.go (less h) :=
  (exists_edge h).choose_spec


lemma edge_eq (h : i ≤ j) {e} (he : e ≫ i.f = j.f ≫ C.go (less h)) : edge h = e := by
  have hp := (edge_f h).trans he.symm
  apply i.cart.ext _ hp
  have hepi := IsPrincipal.epi (f := (baseMap i.f).unop) i.principal
  apply Quiver.Hom.unop_inj
  rw [← cancel_epi (baseMap i.f).unop, ← unop_comp, ← unop_comp,← baseMap_comp,
    ← baseMap_comp,hp]

lemma edge_id (i : C.Seat ξ) : edge (le_refl i) = 𝟙 _ := edge_eq _ (by simp [C.id])

lemma edge_trans (h : i ≤ j) (g : j ≤ l) : edge (h.trans g) = edge g ≫ edge h :=
  edge_eq _ (by rw [Category.assoc,edge_f,← Category.assoc,edge_f,Category.assoc,C.comp])

lemma le_of_unit (h : i.S ≤ j.S)
    (hu : IsUnit ((baseMap j.f).unop ((baseMap (C.go h)).unop i.a))) : i ≤ j := by
  have hu : IsUnit ((baseMap (j.f ≫ C.go h)).unop i.a) := by rw [baseMap_comp]; exact hu
  obtain ⟨e,eq⟩ := IsPrincipal.exists_lift (f := (baseMap i.f).unop) i.principal _ hu
  exact ⟨h,_,i.cart.lift_fac _ e.op (Quiver.Hom.unop_inj eq.symm)⟩

lemma good_up {S} (h : i.S ≤ S) : (baseMap (C.go h)).unop i.a ∉ (C.point ξ S).asIdeal := by
  change i.a ∉ (spaceMap (baseMap (C.go h)) (C.point ξ S)).asIdeal
  rw [point_go]; exact i.good


variable [IsSite D]

lemma common {S} (hi : i.S ≤ S) (hj : j.S ≤ S) :
    ∃ l, i ≤ l ∧ j ≤ l ∧ l.S = S := by
  let a := (baseMap (C.go hi)).unop i.a
  let b := (baseMap (C.go hj)).unop j.a
  let l := Lift.ofFlat (C.box S) _ (principal_toAway _ (a*b)).flat
  have hp : IsPrincipal (baseMap l.f) (a*b) := by rw [l.base]; exact principal_toAway ..
  have good := Ideal.IsPrime.mul_notMem inferInstance (good_up hi) (good_up hj)
  have hu := IsPrincipal.map_unit (f := (baseMap l.f).unop) hp
  rw [map_mul,(Commute.all ..).isUnit_mul_iff] at hu
  refine ⟨⟨S,l.test,l.f,l.cartesian,_,hp,good⟩,le_of_unit hi hu.1,le_of_unit hj hu.2,rfl⟩

lemma refine_local {P : ∀ ⦃Y⦄, (Y ⟶ i.X) → Prop} (h : Locally i.X P) :
    ∃ j, ∃ h : i ≤ j, j.S = i.S ∧ P (edge h) := by
  obtain ⟨c,hc,hP⟩ := h.principal (i.principal.fppfClosed (C.closed _))
  obtain ⟨p,hp⟩ := i.principal.space_range.ge (show C.point ξ i.S ∈ _ from i.good)
  obtain ⟨m,y,rfl⟩ := hc.joint p
  obtain ⟨_,_,hc⟩ := hc
  obtain ⟨a,h⟩ := (hc m).comp_exists i.principal
  rw [← baseMap_comp] at h

  have good : a ∉ (C.point ξ i.S).asIdeal :=
    h.space_range.le (show C.point ξ i.S ∈ _ from ⟨y,by simpa using hp⟩)
  let j : C.Seat ξ := ⟨i.S,_,_,(c.cartesian m).comp i.cart,_,h,good⟩
  have e : c.f m ≫ i.f = j.f ≫ C.go (le_refl i.S) := by rw [C.id,Category.comp_id]
  refine ⟨j, ⟨_,_,e⟩,rfl,?_⟩
  rw [edge_eq _ e]
  exact Locally.holds (hP m)


lemma common_total (i j : C.Seat ξ) : ∃ l, i ≤ l ∧ j ≤ l ∧ l.S = Sect.total :=
  common i.S.le_all j.S.le_all

instance : IsDirectedOrder (C.Seat ξ) where
  directed i j := let ⟨l,h,g,_⟩ := common_total i j; ⟨l,h,g⟩

variable (C ξ)

/-- Column points. -/
abbrev columns : Hyper.Columns D.J where
  I := C.Seat ξ
  X := Seat.X
  col i := i.S.val
  edge := edge
  edge_id := edge_id
  edge_trans := edge_trans
  exists_col s h := ⟨C.start ξ ⟨s,h⟩, rfl⟩
  common s h _ _ hi hj := let ⟨l,hi,hj,e⟩ := common (S := ⟨s,h⟩) hi hj; ⟨l,hi,hj,congrArg Subtype.val e⟩
  cover i R h :=
    let ⟨j,h,e,hR⟩ := refine_local (i := i) (P := fun _ f => R f)
      (Locally.of_sieve h (fun _ _ h => h))
    ⟨j,h,congrArg Subtype.val e,hR⟩

end Rack
end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup
