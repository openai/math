module

public import OAI.NumberTheory.ShaAV.Poincare.Sub
import OAI.NumberTheory.ShaAV.Torus.Division
import OAI.NumberTheory.ShaAV.AV.Equations

/-!
# Descent of abelian subvarieties

Every abelian subvariety of an abelian variety over a number field, even when taken over ℂ, is
itself defined over a number field. Use the algebraicity and density of torsion points.
-/

public section

namespace SAV.AV.GoodSubgroup

open OAI.NumberTheory.ShaFiniteness

variable {X : AV} {H : AddSubgroup X}

theorem val_act (h : X.GoodSubgroup H) {g : AutC} (hg : h.av.toPV.Stable g)
    (x : h.av) : (h.av.act g x).val = X.act g x.val :=
  (PV.act_eq (X := X) (funext (hg.coord_act x))).symm

theorem descends [TorusKit] (h : X.GoodSubgroup H)
    {F : Amb} [NumberField F] (d : X.Defined F) :
    ∃ K : Amb, NumberField K ∧ F ≤ K ∧ h.av.Defined K := by
  haveI := d.algebraic
  have da : h.av.toPV.Defined alg := by
    letI := h.av.top
    apply PV.defined_of_dense
    apply dense_iff_closure_eq.mpr
    apply h.av.dense_torsion 2 (by decide) _ isClosed_closure
    intro m x hx
    exact subset_closure (X.alg_torsion (x := x.val) (n := 2 ^ m) (by positivity)
      (congrArg Subtype.val hx))
  obtain ⟨L, hL, dL⟩ := da.exists_numberField
  have dK : h.av.toPV.Defined (F ⊔ L) := dL.mono le_sup_right
  refine ⟨F ⊔ L, inferInstance, le_sup_left, dK.up (fun g hg x y ↦ ?_)⟩
  apply Subtype.ext
  change (h.av.act g (x + y)).val = (h.av.act g x).val + (h.av.act g y).val
  rw [h.val_act (dK hg), h.val_act (dK hg), h.val_act (dK hg)]
  exact (d.mono le_sup_left hg).act_add x.val y.val

end SAV.AV.GoodSubgroup
