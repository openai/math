module

public import OAI.NumberTheory.Langlands.TitsOps
public import OAI.NumberTheory.Langlands.LMS.SolarDefs
import OAI.NumberTheory.Langlands.LMS.Solar.SolarOrder
import OAI.NumberTheory.Langlands.LMS.Centered
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-!
# The Tits metric system
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LMS

open Geometry.Langlands

open _root_.Filter Topology

variable {C : Ac} [Tensor C] [Rows C] (S : LMS C) {A B : Row C}

theorem sumEnd_interval (h : A.Same B)
    {ξ ξ' : Tits (S A)} {η : Tits (S B)} {ζ : Tits (S h.sum)}
    (hle : S.sumEnd h ξ η ≤ ζ) (hge : ζ ≤ S.sumEnd h ξ' η) :
    ∃ θ, ζ = S.sumEnd h θ η := by
  have H (t) : ∃ x, ζ.ray 0 t = S.sum h x (η.ray 0 t) := by
    have hs := Tits.ray_mono hle 0 t
    have ht := Tits.ray_mono hge 0 t
    rw [sumEnd_ray_zero] at hs ht
    exact S.sum_interval _ hs ht
  choose f hf using H
  have hi (s t) (hs : 0 ≤ s) (ht : s ≤ t) : interp 0 (f t) (s/t) = f s := by
    have E := ζ.interp_ray_div 0 hs ht
    rw [hf, hf, ← S.sum_zero_zero h, ← sum_interp, sum_inj] at E
    exact E.1
  obtain ⟨θ, hθ⟩ := exists_ray_of_interp 0 f hi
  exact ⟨θ, Tits.unique 0 fun s hs => by rw [sumEnd_ray_zero, hθ s hs, hf]⟩

theorem rk_eq_rk_eval (ξ : Tits (S A)) : rk ξ = rk (ξ.ray 0 1) := by
  simp [ξ.rk_ray _ zero_le_one]

theorem gap_act_shearEnd (ξ η : Tits (S A)) :
    2 * gap (S.actEnd (.shear (.refl A) (aid _)) (S.sumEnd .rfl ξ η)) (S.sumEnd .rfl ξ η)
      = gap ξ η := by
  have hx := ξ.tracks_ray 0
  have hy := η.tracks_ray 0
  have h := S.tracks_sum .rfl hx hy
  refine tendsto_nhds_unique (((S.tracks_act _ h).tendsto_gap h).const_mul 2)
    ((hx.tendsto_gap hy).congr fun t => ?_)
  rw [← mul_div_assoc, S.gap_shear]

section

attribute [local simp] actEnd_ray_zero sumEnd_ray_zero mulEnd_ray_zero

noncomputable def far : LMS C where
  Pt A := Tits (S A)
  complete _ _ := inferInstance
  cat _ _ := inferInstance
  mass A := Tits.mass.trans (S.mass A)
  rk_zero _ := Tits.rk_zero
  act := S.actEnd
  sum := S.sumEnd
  mul := S.mulEnd
  act_refl x := Tits.unique 0 fun _ _ => by simp
  act_trans e f x := Tits.unique 0 fun _ _ => by simp [S.act_trans]
  act_zero e := Tits.unique 0 fun _ _ => by simp
  act_sum e f h x y := Tits.unique 0 fun _ _ => by simp [S.act_sum]
  act_sumAssoc h k x y z := Tits.unique 0 fun _ _ => by simp [S.act_sumAssoc]
  act_sumComm h x y := Tits.unique 0 fun _ _ => by simp [S.act_sumComm]
  sum_zero_zero h := Tits.unique 0 fun _ _ => by simp
  act_mul e f x y := Tits.unique 0 fun _ _ => by simp [S.act_mul]
  act_mulAssoc x y z := Tits.unique 0 fun _ _ => by simp [S.act_mulAssoc]
  act_mulComm x y := Tits.unique 0 fun _ _ => by simp [S.act_mulComm]
  act_oneMul x := Tits.unique 0 fun _ _ => by simp [S.act_oneMul]
  act_mulOne x := Tits.unique 0 fun _ _ => by simp [S.act_mulOne]
  act_sumMul h x y z := Tits.unique 0 fun _ _ => by simp [S.act_sumMul]
  act_mulSum h x y z := Tits.unique 0 fun _ _ => by simp [S.act_mulSum]
  mul_zero_zero A B := Tits.unique 0 fun _ _ => by simp
  rk_act e x := by simp [S.rk_eq_rk_eval]
  rk_sum h x y := by simp only [S.rk_eq_rk_eval, sumEnd_ray_zero, S.rk_sum]
  rk_mul x y := by simp [S.rk_eq_rk_eval, S.rk_mul]
  act_shift e x r := Tits.unique 0 fun _ ht => by
    simp [Tits.shift_ray _ _ _ ht, S.act_shift]
  sum_shift h x y r := Tits.unique 0 fun _ ht => by
    simp [Tits.shift_ray _ _ _ ht, S.sum_shift]
  shift_mul x y r := Tits.unique 0 fun _ ht => by
    simp [Tits.shift_ray _ _ _ ht, S.shift_mul]
  act_mono e x y hxy :=
    (S.tracks_act e (x.tracks_ray 0)).le (S.tracks_act e (y.tracks_ray 0))
      (.of_forall fun t => S.act_mono _ (Tits.ray_mono hxy 0 t))
  sum_sup h x x' y y' := by
    apply (S.tracks_sum h ((x.tracks_ray 0).sup (x'.tracks_ray 0))
      ((y.tracks_ray 0).sup (y'.tracks_ray 0))).unique
    simp_rw [S.sum_sup]
    exact (S.tracks_sum h (x.tracks_ray 0) (y.tracks_ray 0)).sup
      (S.tracks_sum h (x'.tracks_ray 0) (y'.tracks_ray 0))
  mul_sup_left x x' y := by
    apply (S.tracks_mul ((x.tracks_ray 0).sup (x'.tracks_ray 0)) (y.tracks_ray 0)).unique
    simp_rw [S.mul_sup_left]
    exact (S.tracks_mul (x.tracks_ray 0) (y.tracks_ray 0)).sup
      (S.tracks_mul (x'.tracks_ray 0) (y.tracks_ray 0))
  sum_interval h := fun hs ht => S.sumEnd_interval h hs ht
  gap_shear := S.gap_act_shearEnd

end

instance : S.far.Cone where
  btc A := inferInstanceAs (BTCone (Tits (S A)))

noncomputable def evalFar : S.far.Solar S where
  toFun ξ := Tits.ray ξ 0 1
  dist_le ξ η := (Tits.dist_ray_le ξ η 0 zero_le_one).trans_eq (one_mul _)
  dist_zero ξ := (Tits.dist_ray_base ξ 0 zero_le_one).trans (one_mul _)
  map_act e ξ := S.actEnd_ray_zero e ξ 1
  map_shift ξ r := (Tits.shift_ray ξ r 0 zero_le_one).trans (by rw [one_mul])
  map_sum h ξ η := S.sumEnd_ray_zero h ξ η 1
  map_mul ξ η := S.mulEnd_ray_zero ξ η 1

theorem evalFar_ray (ξ : S.far A) (t : ℝ) :
    S.evalFar (dilate t ξ) = Tits.ray ξ 0 t := by
  change Tits.ray (dilate t (ξ : Tits _)) 0 1 = _
  rcases le_total t 0 with ht | ht
  · erw [← dilate_clamp, max_eq_right ht, zero_dilate, Tits.zero_ray, Tits.ray_nonpos _ _ ht]
  · erw [Tits.dilate_ray _ _ _ ht, mul_one]

instance [S.Pure] : S.far.Pure where
  centered ξ h := (S.evalFar.centered_iff ξ).mp
    (Pure.centered _ ((S.evalFar.rk_map ξ).trans h))

end OAI.NumberTheory.Langlands.LMS
