module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Display.Eqn
public import OAI.NumberTheory.Langlands.FundamentalCurve.Record.Chart.Model

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Record.Chart

open Sites Display CategoryTheory

variable {k : Type} [CommRing k] {κ : Cardinal} (X : Chart κ (Aff k))
variable (I : Ideal X.obj.unop)

/-- A chart ideal gives an equation on the stack provided it's invariant under row step. -/
def eqn : X.model.Eqn :=
  .make fun a => I.map (coeff (pt a))

theorem eqn_on (h : ∀ m, I.map (coeff (X.act m)) = I) (a) :
    (X.eqn I).on a = I.map (coeff (pt a)) := by
  apply Eqn.make_on
  intro a b f
  have ind {p q : a ⟶ X.universal} (r : LiftRel p q) :
      I.map (coeff (baseMap p)) = I.map (coeff (baseMap q)) := by
    induction r with
    | rel _ _ h' =>
        obtain ⟨m, rfl⟩ := h'
        rw [baseMap_comp, map_coeff_comp, base_step, h m]
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have e := ind (toChart_rel f)
  rw [baseMap_comp, base_toChart, base_toChart, map_coeff_comp] at e
  exact e.symm

theorem eqn_universal (h : ∀ m, I.map (coeff (X.act m)) = I) :
    (X.eqn I).on X.universal = I :=
  (X.eqn_on _ h X.universal).trans (map_coeff_id I)

end OAI.NumberTheory.Langlands.FundamentalCurve.Record.Chart
