module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Record.Pseudo
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Patch

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Record

open Sites Chart CategoryTheory

variable {k : Type} [CommRing k] {κ : Cardinal}
variable {B C : Chart κ (Aff k)}
variable {s : Map B C}

/-- Given the substitution push of a test, land on the target chart by any record plan. -/
def TransportOne.arrive (T : TransportOne s) (a : B.model.Test) (p : s.Plan) :
    T.push.obj a ⟶ C.universal :=
  T.cmp (T.place a) (choice s a p) ≫ toChart _

theorem TransportOne.base_arrive (T : TransportOne s) (a : B.model.Test) (p : s.Plan) :
    baseMap (T.arrive a p) = pt a ≫ s.run p := by
  change baseMap (T.cmp (T.place a) (choice s a p) ≫ toChart _) = _
  erw [baseMap_comp, T.base_cmp, base_toChart]
  exact Category.id_comp _

/-- The chart-to-chart arrow. -/
def TransportOne.sub (T : TransportOne s) (p : s.Plan) :
    T.push.obj B.universal ⟶ C.universal :=
  T.arrive _ p

theorem TransportOne.base_sub (T : TransportOne s) (p : s.Plan) :
    baseMap (T.sub p) = s.run p :=
  (T.base_arrive _ p).trans (Category.id_comp _)

theorem TransportOne.eqn_on (T : TransportOne s) (p : s.Plan) (I : C.model.Eqn) :
    I.on (T.push.obj B.universal) = (I.on C.universal).map (coeff (s.run p)) := by
  have h := I.map (T.sub p)
  rw [T.base_sub] at h
  exact h.symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Record
