module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PuncturedLine
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.RootCoordinates

/-!
# Coordinates on a punctured affine line

The divisor and map define a root chart.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PuncturedLineData

open Puiseux Polynomial

variable {A : Type} [CommRing A] (C : PuncturedLineData A)
variable {S : Type*} [CommRing S]

def ClearAt (a : A) : Prop := ∀ i ∈ C.holes, a ≠ i → IsUnit (a - i)

lemma clearAt_hole {a : A} (ha : a ∈ C.holes) : C.ClearAt a := C.sep a ha

section Center

variable (a : A) (ha : C.ClearAt a)
include ha

open Classical in
/-- Chart centered at a. -/
def tab : Tab A where
  d := ∏ i ∈ C.holes.erase a, (X + Polynomial.C (a - i))
  clear := by
    rw [coeff_zero_prod, IsUnit.prod_iff]
    intro i hi
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hi
    simpa using ha i mem (Ne.symm ne)

lemma tab_d [DecidableEq A] :
    (C.tab a ha).d = ∏ i ∈ C.holes.erase a, (X + Polynomial.C (a - i)) := by
  unfold tab
  simp only
  congr 1
  ext
  simp only [Finset.mem_erase]

lemma tab_unit_iff (x : A →+* S) (t : S) :
    IsUnit ((C.tab a ha).d.eval₂ x t) ↔
      ∀ i ∈ C.holes, i ≠ a → IsUnit (t + x a - x i) := by
  classical
  simp only [tab_d, eval₂_finsetProd, eval₂_sub, eval₂_add, eval₂_X, eval₂_C, map_sub,
    IsUnit.prod_iff, Finset.mem_erase, ← add_sub_assoc, and_imp]
  exact ⟨fun h i hi hn => h i hn hi, fun h i hn hi => h i hi hn⟩

/-- Map from the punctured chart. -/
def toTab : C.B →+* (C.tab a ha).L :=
  C.ptHom (algebraMap A _) ((C.tab a ha).z + algebraMap A _ a) (by
    intro i hi
    by_cases h : i = a
    · rw [h, add_sub_cancel_right]
      exact (C.tab a ha).z_unit
    · exact (C.tab_unit_iff a ha _ _).mp (C.tab a ha).clear_z i hi h)

@[simp] lemma toTab_base (b : A) :
    C.toTab a ha (algebraMap A _ b) = algebraMap A _ b :=
  C.ptHom_base ..

@[simp] lemma toTab_w :
    C.toTab a ha C.w = (C.tab a ha).z + algebraMap A _ a :=
  C.ptHom_w ..

/-- Map from unpunctured chart (ordinary center). -/
def toTabR (hn : a ∉ C.holes) : C.B →+* (C.tab a ha).R :=
  C.ptHom (algebraMap A _) ((C.tab a ha).w + algebraMap A _ a)
    (fun i hi => (C.tab_unit_iff a ha _ _).mp (C.tab a ha).clear_w i hi
      (fun h => hn (h ▸ hi)))

lemma toTabR_toTab (hn) :
    (algebraMap _ _).comp (C.toTabR a ha hn) = C.toTab a ha := by
  apply C.hom_ext
  · intro b
    rw [RingHom.comp_apply, toTabR, ptHom_base, toTab_base,
      ← IsScalarTower.algebraMap_apply]
  · rw [RingHom.comp_apply, toTabR, ptHom_w, toTab_w,
      map_add, ← IsScalarTower.algebraMap_apply, Tab.z]

end Center

section Infinity

variable (a : A)

/-- Chart at infinity; coordinate 1/(w−a).
Take a to be one of the finite punctures to avoid losing any extra point.
-/
def tabInf : Tab A where
  d := ∏ i ∈ C.holes, (1 + X * Polynomial.C (a - i))
  clear := by
    rw [coeff_zero_prod, IsUnit.prod_iff]
    intro i _
    simp

lemma tabInf_d : (C.tabInf a).d =
    ∏ i ∈ C.holes, (1 + X * Polynomial.C (a - i)) := rfl

lemma tabInf_unit_iff (x : A →+* S) (t : Sˣ) :
    IsUnit ((C.tabInf a).d.eval₂ x (t : S)) ↔
      ∀ i ∈ C.holes, IsUnit ((↑(t⁻¹) : S) + x a - x i) := by
  rw [tabInf_d, eval₂_finsetProd, IsUnit.prod_iff]
  refine forall₂_congr fun i _ => ?_
  rw [eval₂_add, eval₂_one, eval₂_mul, eval₂_X, eval₂_C, map_sub,
    ← Units.mul_inv t, ← mul_add, IsUnit.mul_iff, and_iff_right t.isUnit,
    ← add_sub_assoc]

def toTabInf : C.B →+* (C.tabInf a).L :=
  C.ptHom (algebraMap A _) _ <|
    (C.tabInf_unit_iff a _ (C.tabInf a).z_unit.unit).mp (C.tabInf a).clear_z

@[simp] lemma toTabInf_base (b : A) :
    C.toTabInf a (algebraMap A _ b) = algebraMap A _ b :=
  C.ptHom_base ..

lemma toTabInf_w :
    C.toTabInf a C.w = ↑((C.tabInf a).z_unit.unit⁻¹) + algebraMap A _ a :=
  C.ptHom_w ..

end Infinity

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PuncturedLineData
