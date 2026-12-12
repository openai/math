module

public import OAI.NumberTheory.Transcendence.Deep.Lisse.CellEt
public import OAI.NumberTheory.Transcendence.Geo.Topos.Assoc

/-! # Presheaf of étale cohomology on étale neighborhoods -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.Cell

universe u

variable {S : Scheme.{0}}
variable (A : Cell (SFT S))

def chartArrow {U V : (EtSite S).Obj} (f : U ⟶ V) :
    Along (A.bch U.hom) (A.bch V.hom) f.left :=
  (A.isCart_bc _).lift (A.bc _) _ f.w

theorem chartArrow_id (U : (EtSite S).Obj) :
    A.chartArrow (𝟙 U) = Along.id _ :=
  (A.isCart_bc U.hom).hom_ext (by simp [chartArrow])

theorem chartArrow_comp {U V W : (EtSite S).Obj} (f : U ⟶ V) (g : V ⟶ W) :
    A.chartArrow (f ≫ g) = (A.chartArrow f).comp (A.chartArrow g) := by
  apply (A.isCart_bc W.hom).hom_ext
  have left := (A.isCart_bc W.hom).lift_base (A.bc U.hom) (f ≫ g).left (f ≫ g).w
  have first := (A.isCart_bc V.hom).lift_base (A.bc U.hom) f.left f.w
  have second := (A.isCart_bc W.hom).lift_base (A.bc V.hom) g.left g.w
  have comp := Along.comp'_base (A.chartArrow f) (A.chartArrow g)
    (f.left ≫ g.left) rfl
  exact left.trans (calc
    ((A.chartArrow f).comp (A.chartArrow g)).base ≫ (A.bc W.hom).base =
        ((A.chartArrow f).base ≫ (A.chartArrow g).base) ≫ (A.bc W.hom).base :=
      congrArg (fun k => k ≫ (A.bc W.hom).base) comp
    _ = (A.chartArrow f).base ≫ (A.bc V.hom).base :=
      (Category.assoc ..).trans (congrArg (fun k => (A.chartArrow f).base ≫ k) second)
    _ = (A.bc U.hom).base := first).symm

/-- Total cohomology on charts. -/
def preHet (R : Type u) [Ring R] (i : ℤ) :
    (EtSite S).Objᵒᵖ ⥤ Type _ where
  obj U := (A.bch U.unop.hom).Het R i
  map f := ↾((A.chartArrow f.unop).pullHet R i)
  map_id U := by
    rw [unop_id, chartArrow_id, Along.pullHet_id]
    rfl
  map_comp f g := by
    rw [unop_comp, chartArrow_comp, Along.pullHet_comp]
    rfl

variable {A} {R : Type u} [Ring R] {i : ℤ} {x : S.GeomPt}

/-- Map on germs: restrict classes to the fiber. -/
def preHetFiber :
    (EtSite S).Stalk (A.preHet R i) x → A.relHet R i x :=
  (EtSite S).germLift _ (fun U t a => chartHet U a x t)
    (fun {_ _} f t a => (A.isCart_bc _).germHet_lift R i (A.isCart_bc _) f.w t a)

theorem preHetFiber_germ (U : (EtSite S).Obj) (t : x.Lift U.hom)
    (a : (A.bch U.hom).Het R i) :
    preHetFiber ((EtSite S).germ (A.preHet R i) t a) = chartHet U a x t := rfl

end OAI.NumberTheory.Transcendence.Cell
