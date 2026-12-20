module

public import OAI.NumberTheory.RankCircuits.LT.Outer.Inside
public import OAI.NumberTheory.RankCircuits.XL.Seed.Might

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Outer

open Nat (Primes)
open XL Gal North Seed Filter

structure Oct where
  r : GRes trio
  R : GQ →* Mat ℂ
  law : Tiara r R

namespace Oct

variable (o : Oct) {g h : GQ}

def ρ : GQ →* Cube := o.r.rho.toHomUnits

lemma local_rho : IsLocallyConstant o.ρ :=
  (IsLocallyConstant.iff_eventually_eq _).mpr fun g => by
    have ev : ∀ᶠ h in nhds g, o.r.rho h ∈ ({o.r.rho g} : Set _) :=
      o.r.continuous.continuousAt.eventually ((isOpen_discrete _).mem_nhds rfl)
    exact ev.mono fun _ e => Units.ext e

lemma det_rho (g) : det3 (o.ρ g) = (cycl₁ trio g : ZMod trio) := o.r.det_rho _

lemma det_in (hg : g ∈ inside) : det3 (o.ρ g) = 1 :=
  (o.det_rho _).trans (mem_inside.mp hg)
lemma det_out (hg : g ∉ inside) : det3 (o.ρ g) = -1 :=
  (o.det_rho _).trans (cycl_out hg)

/-- Quaternion subgroup pulled back. -/
def quats : Subgroup GQ := palm.comap o.ρ

instance : o.quats.Normal := by unfold quats; infer_instance

lemma quats_open : IsOpen (o.quats : Set GQ) := o.local_rho palm

lemma quats_inside : o.quats ≤ inside :=
  fun _ hg => mem_inside.mpr ((o.det_rho _).symm.trans (palm_det hg))

lemma quats_cases (hg : g ∈ o.quats) :
    Scalar (o.ρ g) ∨ Quarter (o.ρ g) := hg

lemma scalar_mem (hg : Scalar (o.ρ g)) : g ∈ o.quats := Or.inl hg
lemma quarter_mem (hg : Quarter (o.ρ g)) : g ∈ o.quats := Or.inr hg

lemma square_cases (hg : g ∉ inside) :
    o.ρ (g^2) = 1 ∨ Quarter (o.ρ (g^2)) := by
  rw [map_pow]; exact outside_square (o.det_out hg)

lemma square_out (hg : g ∉ inside) : g^2 ∈ o.quats :=
  (o.square_cases hg).elim (fun e => o.scalar_mem (Or.inl e)) o.quarter_mem

lemma cube_scalar (hg : g ∈ inside) (ng : g ∉ o.quats) :
    Scalar (o.ρ (g^3)) := by rw [map_pow]; exact inside_cube (o.det_in hg) ng

lemma cube_in (hg : g ∈ inside) : g^3 ∈ o.quats := by
  by_cases ng : g ∈ o.quats
  · exact o.quats.pow_mem ng _
  exact o.scalar_mem (o.cube_scalar hg ng)

lemma thirds (hg : g ∈ inside) (ng : g ∉ o.quats)
    (hh : h ∈ inside) (nh : h ∉ o.quats) :
    g*h ∈ o.quats ∨ g*h⁻¹ ∈ o.quats := by
  change o.ρ _ ∈ palm ∨ o.ρ _ ∈ palm
  simp only [map_mul,map_inv]
  exact palm_three (o.det_in hg) (o.det_in hh) ng nh

@[elab_as_elim]
lemma mat_ind {P : Mat F3 → Prop} (z)
    (zero : P 0)
    (add : ∀ x y, P x → P y → P (x+y))
    (smul : ∀ (a : F3) x, P x → P (a • x))
    (rep : ∀ g ∈ inside, P (o.ρ g).val) : P z := by
  have sz : z ∈ Submodule.span F3 ((fun g => (o.ρ g).val) '' (inside : Set GQ)) := by
    have ade : Submodule.span F3 ((fun g => (o.ρ g).val) '' (inside : Set GQ)) = ⊤ :=
      o.law.adequate
    rw [ade]; exact Submodule.mem_top
  induction sz using Submodule.span_induction with
  | mem _ h => obtain ⟨_,hg,rfl⟩ := h; exact rep _ hg
  | zero => exact zero
  | add _ _ _ _ hx hy => exact add _ _ hx hy
  | smul _ _ _ hx => exact smul _ _ hx

private lemma central {z : Mat F3}
    (hz : ∀ g ∈ inside, z * (o.ρ g).val = (o.ρ g).val * z)
    (x : Mat F3) :
    z*x = x*z := by
  induction x using o.mat_ind with
  | zero => simp
  | add x y hx hy => rw [mul_add,add_mul,hx,hy]
  | smul _ _ hx => rw [smul_mul_assoc,mul_smul_comm,hx]
  | rep _ hg => exact hz _ hg

private lemma noncentral (x : Cube) (nx : ¬Scalar x) :
    ∃ g ∈ inside, x * o.ρ g ≠ o.ρ g * x := by
  by_contra! all
  have hz g (hg : g ∈ inside) : x.val * (o.ρ g).val = (o.ρ g).val * x.val :=
    congrArg Units.val (all g hg)
  have : x.val ∈ Set.range (Matrix.scalar _) :=
    Matrix.mem_range_scalar_of_commute_single (fun _ _ _ => (o.central hz _).symm)
  obtain ⟨r,e⟩ := this
  apply nx
  rcases signs r with rfl|rfl|rfl
  · exact (x.ne_zero (e.symm.trans (map_zero _))).elim
  · exact Or.inl (Units.ext (e.symm.trans (map_one _)))
  · rw [map_neg,map_one] at e; exact Or.inr (Units.ext e.symm)

private lemma nonscalar : ∃ g ∈ inside, ¬ Scalar (o.ρ g) := by
  by_contra! all
  have z (x : Mat F3) : x 0 1 = 0 := by
    induction x using o.mat_ind with
    | zero => simp
    | add _ _ hx hy => simp [hx,hy]
    | smul _ _ hx => simp [hx]
    | rep _ hg => rcases all _ hg with e|e <;> simp [e]
  exact one_ne_zero (z (Matrix.of fun _ _ => 1))

private lemma scalar_comm {x : Cube} (h : Scalar x) (y : Cube) :
    x*y=y*x := by rcases h with rfl|rfl <;> simp

lemma quarter_exists : ∃ g, Quarter (o.ρ g) := by
  by_contra! n
  have com a (ha : a ∈ o.quats) (y : Cube) :=
    scalar_comm ((o.quats_cases ha).resolve_right (n _)) y
  obtain ⟨g,hg,ng⟩ := o.nonscalar
  obtain ⟨h,hh,d⟩ := o.noncentral _ ng
  apply d
  by_cases gq : g ∈ o.quats
  · exact com _ gq _
  by_cases hq : h ∈ o.quats
  · exact (com _ hq _).symm
  rcases o.thirds hg gq hh hq with gh|gh
  · have e := com _ gh (o.ρ h)
    rw [map_mul, ← mul_assoc (o.ρ h)] at e
    exact mul_right_cancel e
  · have e := com _ gh (o.ρ h)
    rw [map_mul,map_inv, inv_mul_cancel_right, ← mul_assoc,
      eq_mul_inv_iff_mul_eq] at e
    exact e

/-- Each quarter in the image has an anticommuting quarter. -/
lemma partner {a : GQ} (qa : Quarter (o.ρ a)) :
    ∃ b, Quarter (o.ρ b) ∧ o.ρ b * o.ρ a = -(o.ρ a * o.ρ b) := by
  obtain ⟨g,hg,d⟩ := o.noncentral _ qa.not_scalar
  have q : Quarter (o.ρ (g*a*g⁻¹)) := by
    rw [map_mul,map_mul,map_inv,Quarter,det3_conj,tr3_conj]
    exact qa
  rcases qa.prod q with e|e|p
  · rw [map_mul,map_mul,map_inv] at e
    exact (d (eq_mul_inv_iff_mul_eq.mp e)).elim
  · have z : o.ρ g * o.ρ a = -(o.ρ a * o.ρ g) := by
      rw [map_mul,map_mul,map_inv, ← neg_eq_iff_eq_neg] at e
      rw [← neg_mul]; exact (eq_mul_inv_iff_mul_eq.mp e).symm
    refine ⟨g, ⟨o.det_in hg, ?_⟩, z⟩
    have t := tr3_conj (o.ρ a) (o.ρ g)
    rw [← neg_eq_iff_eq_neg] at z
    rw [← z,neg_mul,mul_inv_cancel_right,tr3_neg] at t
    exact (by decide : ∀ x : F3, -x=x → x=0) _ t
  · exact ⟨_,q,qa.anti q p⟩

lemma outside_exists : ∃ g : GQ, g ∉ inside ∧ Quarter (o.ρ (g^2)) := by
  have : ∃ g : GQ, g ∉ inside ∧ tr3 (o.ρ g) ≠ 0 := by
    by_contra! all
    let x := o.ρ conjInf
    have z (y : Mat F3) : (x.val * y).trace = 0 := by
      induction y using o.mat_ind with
      | zero => simp
      | add _ _ hx hy => rw [mul_add, Matrix.trace_add, hx, hy, add_zero]
      | smul _ _ hy => rw [mul_smul_comm, Matrix.trace_smul, hy, smul_zero]
      | rep g hg =>
        change tr3 (o.ρ conjInf * _) = 0
        rw [← map_mul]
        exact all _ (mt (inside.mul_mem_cancel_right hg).mp conj_out)
    have e := z (x⁻¹).val
    rw [← Units.val_mul,mul_inv_cancel,Units.val_one,Matrix.trace_fin_two] at e
    exact (by decide : (1:F3)+1 ≠ 0) e
  obtain ⟨g,hg,t⟩ := this
  refine ⟨g,hg,?_⟩
  rw [map_pow]
  refine ⟨by simp [o.det_out hg], ?_⟩
  rw [tr3,Units.val_pow_eq_pow_val,trace_square, ← det3_eq,o.det_out hg]
  rcases (signs _).resolve_left (show (o.ρ g).val.trace ≠ 0 from t) with h|h <;>
    rw [h] <;> decide

end Oct

end OAI.NumberTheory.RankCircuits.LT.Outer
