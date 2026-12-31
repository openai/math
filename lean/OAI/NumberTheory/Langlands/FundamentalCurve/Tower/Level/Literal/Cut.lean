module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.Hush
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Orders.Pull
public import OAI.NumberTheory.Langlands.FundamentalCurve.See
import OAI.NumberTheory.Langlands.FundamentalCurve.SeeOps
import OAI.NumberTheory.Langlands.FundamentalCurve.Reading.Beta

/-!
# Reading a deletion unit over a basic open
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal
@[expose] public section

open Sites HeckeLFunctions Orders PrimeSpectrum CategoryTheory

variable {k : Type} [Field k] {R : CommAlgCat.{0} k}

def Cut (U : SpecOpen R) (u : (Reg.O U)ˣ) (x y : R) : Prop :=
  ∃ a b, u = a / b ∧ a.val = Reg.inc U x ∧ b.val = Reg.inc U y

lemma cut_basic (g : R) (u : (Reg.O (basicOpen g))ˣ) :
    ∃ x y, Cut (basicOpen g) u x y := by
  let U := basicOpen g
  obtain ⟨⟨x,y⟩,eq⟩ := IsLocalization.surj (Submonoid.powers g) (Reg.val u.val)
  have vb : IsUnit (Reg.inc U y.val) := by
    rw [← Reg.val.symm_apply_apply (Reg.inc U y.val), Reg.val_inc]
    exact (IsLocalization.map_units _ y).map _
  refine ⟨x,y,u * vb.unit,vb.unit,(mul_div_cancel_right ..).symm,?_,rfl⟩
  apply Reg.val.injective
  rw [Units.val_mul, map_mul, IsUnit.unit_spec, Reg.val_inc, Reg.val_inc]
  exact eq

variable {U V : SpecOpen R} {u : (Reg.O U)ˣ} {x y : R}

lemma Cut.res (c : Cut U u x y) (h : V ≤ U) :
    Cut V (unitsMap (Reg.resO h) u) x y := by
  obtain ⟨a,b,rfl,ha,hb⟩ := c
  refine ⟨_,_,map_div _ _ _,?_,?_⟩
  · change Reg.resO h a.val = _
    rw [ha]
    exact ConcreteCategory.congr_hom (Reg.inc_resO h) x
  · change Reg.resO h b.val = _
    rw [hb]
    exact ConcreteCategory.congr_hom (Reg.inc_resO h) y

lemma Cut.res₂ {W : SpecOpen R} (h : V ≤ U)
    (c : Cut V (unitsMap (Reg.resO h) u) x y) (j : W ≤ V) :
    Cut W (unitsMap (Reg.resO (j.trans h)) u) x y := by
  rw [← Reg.resO_resO h j]
  exact c.res j

variable {L : Type} [Ring L] [Algebra k L] {m : Meter k L} {r : Reading k L R}

lemma sees_basic {g : R} (h : ∀ i, IsUnit (r.eval i g)) : r.Sees (basicOpen g) := by
  apply Orders.lands_basic
  exact IsLocalization.map_units _ (⟨g,h⟩ : r.denom)

lemma Cut.hushed [m.Regular] {fee : L → ℝ} [m.Carries fee]
    (h : V ≤ U) (c : Cut V (unitsMap (Reg.resO h) u) x y)
    (hr : r.OK m) (j : r.Sees V) {D : Trop k R} {b : ℝ}
    (hb : ∀ j' : r.Sees U,
      (r.see j').beta fee |Trop.map (Reg.inc U).hom D - Trop.prin k u| < b) :
    Hushed m fee r D x y b := by
  obtain ⟨v,w,e,hv,hw⟩ := c
  refine ⟨_,_,_,(Reg.inc V).hom,r.see j,v,w,
    Reading.see_comp_inc _, hr.see j, hv, hw, ?_⟩
  specialize hb (j.mono h)
  rw [← Reading.see_res j h, (hr.see j).beta_comp, Trop.map_abs, map_sub,
    ← Trop.map_comp, Trop.map_prin] at hb
  rw [← Reg.inc_resO h, ← e]
  exact hb

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal
