module

public import OAI.NumberTheory.Langlands.OCGlobal
import OAI.NumberTheory.Langlands.OC.CoherentScalar
public import OAI.NumberTheory.Langlands.PlacesBoxBound
import OAI.CategoryTheory.Langlands.TensorUnitCoherence
import OAI.NumberTheory.Langlands.OC.RealizationBasic

/-!
Place links supplied by ordinary data, via coherent budgeted global scalars.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC

open CategoryTheory.Langlands

open scoped Ac
open ArithmeticIntersections


section

open Arith

variable {R : Arith}

private theorem form (v : R.Place) (a : ℝ) :
    (R.unit.twist (v.twist a)).form = (v.lineBundle a).form := by
  rw [Bundle.form_twist, v.form_lineBundle]
  exact add_zero (v.path a)

private theorem integral {v w : R.Place} {f a b}
    (h : R.unit.Budget R.unit f (w.twist b - v.twist a)) :
    (v.lineBundle a).Integral (w.lineBundle b) f := by
  have h' := h.move (v.twist a)
  rw [sub_add_cancel, ← Bundle.integral_form, form, form] at h'
  exact Bundle.integral_form .. |>.mp h'

private theorem unit_square (f g : Mor (tUnit R.G) (tUnit R.G)) :
    (tLUnit (tUnit R.G)).hom ≫ₐ f ≫ₐ g =
      f ⊗ₐ g ≫ₐ (tLUnit (tUnit R.G)).hom := by
  rw [← wr_seq_wl, Mor.seq_assoc, tLUnit_nat, tLUnit_tUnit, ← Mor.seq_assoc,
    ← Mor.seq_assoc, tRUnit_nat]

private theorem link {v w : R.Place}
    (f : ℝ → Mor (tUnit R.G) (tUnit R.G)) (h0 : f 0 = aid _)
    (hadd : ∀ a b, f (a+b) = f a ≫ₐ f b)
    (hf : ∀ a b, v.weight * a = w.weight * b →
      R.unit.Budget R.unit (f a) (w.twist b - v.twist a)) :
    Nonempty (v.Link w) := by
  have mk (a b) (h : v.weight * a = w.weight * b) :
      ∃ e : IsoA (v.line a) (w.line b),
      (v.lineBundle a).map (w.lineBundle b) e.hom = f a := by
    let e : IsoA (v.lineBundle a).gen (w.lineBundle b).gen := {
      hom := f a
      inv := f (-a)
      hom_inv := by rw [← hadd, add_neg_cancel, h0]; rfl
      inv_hom := by rw [← hadd, neg_add_cancel, h0]; rfl }
    have ea : (v.lineBundle a).Integral (w.lineBundle b) e.hom :=
      integral (hf _ _ h)
    have eb : (w.lineBundle b).Integral (v.lineBundle a) e.inv := by
      have hb := hf (-a) (-b) (by rw [mul_neg, mul_neg, h])
      rw [v.twist_neg, w.twist_neg, neg_sub_neg] at hb
      exact integral hb
    exact ⟨_, ea.map_liftIso_hom eb⟩
  choose e he using mk
  refine ⟨⟨e _ _, fun h => ?_, ?_⟩⟩
  · apply (v.lineBundle 0).map_injective R.unit
    rw [Bundle.map_seq _ (w.lineBundle 0), he, h0, v.map_lineUnit_hom,
      w.map_lineUnit_hom]
    exact Mor.aid_seq (aid (tUnit R.G))
  · intro a b c x y z h h'
    subst c
    intro ha hb hc
    apply ((v.lineBundle a).tensor (v.lineBundle b)).map_injective (w.lineBundle z)
    rw [Bundle.map_seq _ (v.lineBundle (a+b)), Bundle.map_seq _
      ((w.lineBundle x).tensor (w.lineBundle y)), v.map_lineMul_hom,
      Bundle.map_tensor, he, he, he, w.map_lineMul_hom, hadd]
    exact unit_square _ _

end

theorem links [AdeleBoxBound] {B : Base} (h : B.Ordinary) {F : LField} (v w : Place F) :
    Nonempty ((B.place F v).Link (B.place F w)) := by
  obtain ⟨s, ⟨r⟩⟩ := h
  have g := r.good F
  let k a := (B.place F v).weight * a / (B.place F w).weight
  let d : ℝ →+ Divisor s F :=
    { toFun := fun a => Divisor.single s w (k a) - Divisor.single s v a
      map_zero' := by simp [k]
      map_add' := fun _ _ => by
        simp only [k, mul_add, add_div, Divisor.single_add, add_sub_add_comm] }
  have hd a : (d a).deg = 0 := by
    have key (z : Place F) t : (Divisor.single s z t).deg = (B.place F z).weight * t := by
      rw [← g.twistLaw.deg, r.path]
      exact (B.place F z).path_deg t
    dsimp only [d, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Divisor.deg_sub, key, key]
    unfold k
    rw [mul_div_cancel₀ _ (B.place F w).weight_pos.ne', sub_self]
  obtain ⟨x, -, hb, h0, ha⟩ := coherentScalar d hd
  apply link (fun a => r.map .one .one (.scalar (x a)))
  · rw [h0, show Mat.scalar (1 : s.ι → F) = .id _ from ?_]
    · exact g.id _
    · funext i y z
      rw [Mat.scalar_apply, Mat.id_apply, Matrix.one_apply, ite_eq_left (Subsingleton.elim y z)]
      rfl
  · intro a b
    refine Eq.trans ?_ (g.seq (A := .one) (B := .one) (C := .one)
      (hb a).admissible (hb b).admissible)
    apply g.congr (hb _).admissible
    filter_upwards [ha a b] with i hi
    funext y z
    rw [Mat.scalar_apply, Mat.seq_apply, Matrix.mul_apply, hi, mul_comm]
    simp [Mat.scalar_apply]
  · intro a b h
    have hba : k a = b := by
      unfold k
      rw [h]
      exact mul_div_cancel_left₀ _ (B.place F w).weight_pos.ne'
    rw [← r.path, ← r.path, ← g.twistLaw.sub, ← hba]
    exact g.budget (A := .one) (B := .one) (hb a)

end OAI.NumberTheory.Langlands.OC
