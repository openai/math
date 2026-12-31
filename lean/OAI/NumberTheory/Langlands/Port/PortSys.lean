module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalSystem
public import OAI.NumberTheory.Langlands.Port.PortLat
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.ArithPortBasic

/-! # Action of ports on the completed local systems -/

public section

namespace OAI.NumberTheory.Langlands.Port

open ArithmeticIntersections
open Arith
open Arith.Place

variable {R : Arith} {A B C D : Row R.B}

theorem exists_row (p : Port A.obj B.obj) :
    ∃ (D : Row R.B) (e : (A * D).Iso B), p = mk D.obj e.toIsoA := by
  obtain ⟨X,e,rfl⟩ := p.exists_mk
  have hX : 0 < (show R.Bundle from X).rank := by
    rw [passive_rank (B := B.bdl) A.rank_pos_bdl (R.obj.iso e)]
    exact div_pos B.rank_pos_bdl A.rank_pos_bdl
  exact ⟨Bundle.row X hX, ⟨e,rfl⟩,rfl⟩

variable [LMS.CompletionTheory.{0}] (p : Port A.obj B.obj) (v : R.Place)

private theorem row_pt (e : (A * D).Iso B) (x : v.Lat A.bdl) :
    v.system.act e (v.system.mul x.pt (0 : v.system D)) =
      Lat.pt (A := B) ((mk D.obj e.toIsoA).lat x) := by
  rw [← Lat.pt_zero, Lat.mul_pt, Lat.act_pt]
  exact congrArg (Lat.pt (A := B)) (lat_mk D.bdl e.toIsoA x).symm

private theorem exists_sys :
    ∃ f : v.system A → v.system B, Isometry f ∧
      ∀ (x : v.Lat A.bdl), f x.pt = Lat.pt (A := B) (p.lat x) := by
  obtain ⟨D,e,rfl⟩ := p.exists_row
  exact ⟨_, (v.system.isometry_act e).comp
    (v.system.isometry_mul_left A (0 : v.system D)), row_pt v e⟩

noncomputable def sys : v.system A → v.system B :=
  (exists_sys p v).choose

theorem isometry_sys : Isometry (p.sys v) :=
  (exists_sys p v).choose_spec.1

theorem sys_pt (x : v.Lat A.bdl) : p.sys v x.pt = Lat.pt (A := B) (p.lat x) :=
  (exists_sys p v).choose_spec.2 x

theorem continuous_sys : Continuous (p.sys v) :=
  (p.isometry_sys v).continuous

@[simp] theorem dist_sys (x y : v.system A) :
    dist (p.sys v x) (p.sys v y) = dist x y :=
  (p.isometry_sys v).dist_eq x y

theorem sys_mk (e : (A * D).Iso B) (x : v.system A) :
    (mk D.obj e.toIsoA).sys v x =
      v.system.act e (v.system.mul x (0 : v.system D)) := by
  induction x using (v.denseRange_pt A).induction_on with
  | hp =>
    exact isClosed_eq (continuous_sys ..) (((v.system.isometry_act e).comp
      (v.system.isometry_mul_left A (0 : v.system D))).continuous)
  | ih x =>
    rw [sys_pt]
    exact (row_pt v e x).symm

@[simp] theorem sys_zero : p.sys v 0 = 0 := by
  obtain ⟨D,e,rfl⟩ := p.exists_row
  rw [sys_mk, LMS.mul_zero_zero, LMS.act_zero]

theorem sys_shift (x : v.system A) (t : ℝ) :
    p.sys v (BT.shift x t) = BT.shift (p.sys v x) t := by
  obtain ⟨D,e,rfl⟩ := p.exists_row
  simp only [sys_mk, LMS.shift_mul, LMS.act_shift]

@[simp] theorem rk_sys (x : v.system A) :
    Ranked.rk (p.sys v x) = Ranked.rk x := by
  obtain ⟨D,e,rfl⟩ := p.exists_row
  simp only [sys_mk, LMS.rk_act, LMS.rk_mul, LMS.rk_zero, add_zero]

@[simp] theorem sys_le_sys (x y : v.system A) :
    p.sys v x ≤ p.sys v y ↔ x ≤ y := by
  obtain ⟨D,e,rfl⟩ := p.exists_row
  simp only [sys_mk, LMS.act_le_act, LMS.mul_le_mul_left_iff]

theorem sys_inf (x y : v.system A) :
    p.sys v (x ⊓ y) = p.sys v x ⊓ p.sys v y := by
  obtain ⟨D,e,rfl⟩ := p.exists_row
  simp only [sys_mk, LMS.mul_inf_left, LMS.act_inf]

theorem sys_sup (x y : v.system A) :
    p.sys v (x ⊔ y) = p.sys v x ⊔ p.sys v y := by
  obtain ⟨D,e,rfl⟩ := p.exists_row
  simp only [sys_mk, LMS.mul_sup_left, LMS.act_sup]

theorem sys_trans (p : Port A.obj B.obj) (q : Port B.obj C.obj)
    (v : R.Place) (x : v.system A) :
    (p.trans q).sys v x = q.sys v (p.sys v x) := by
  induction x using (v.denseRange_pt A).induction_on with
  | hp => exact isClosed_eq (continuous_sys ..) ((q.continuous_sys v).comp (p.continuous_sys v))
  | ih x =>
    rw [sys_pt, sys_pt, sys_pt]
    exact congrArg (Lat.pt (A := C)) (lat_trans p q x)

theorem sys_ofIso (e : A.Iso B) (x : v.system A) :
    (ofIso e.toIsoA).sys v x = v.system.act e x := by
  induction x using (v.denseRange_pt A).induction_on with
  | hp => exact isClosed_eq (continuous_sys ..) (v.system.continuous_act e)
  | ih x =>
    rw [sys_pt, Lat.act_pt]
    exact congrArg (Lat.pt (A := B)) (lat_ofIso _ x)

theorem sys_inl (B : Row R.B) (x : v.system A) :
    (inl A.obj B.obj).sys (B := A * B) v x = v.system.mul x 0 := by
  have e := sys_mk v (.refl (A * B)) x
  rw [LMS.act_refl] at e
  exact e

theorem sys_inr (A : Row R.B) (x : v.system B) :
    (inr A.obj B.obj).sys (B := A * B) v x = v.system.mul 0 x := by
  have e := sys_mk v (.mulComm B A) x
  rw [LMS.act_mulComm] at e
  exact e

theorem sys_tensor (p : Port A.obj C.obj) (q : Port B.obj D.obj)
    (v : R.Place) (x : v.system A) (y : v.system B) :
    (p.tensor q).sys (A := A * B) (B := C * D) v (v.system.mul x y) =
      v.system.mul (p.sys v x) (q.sys v y) := by
  induction x using (v.denseRange_pt A).induction_on with
  | hp =>
    apply isClosed_eq
    · exact (continuous_sys ..).comp (v.system.isometry_mul_left A y).continuous
    · exact (v.system.isometry_mul_left C _).continuous.comp (p.continuous_sys v)
  | ih x =>
    induction y using (v.denseRange_pt B).induction_on with
    | hp =>
      apply isClosed_eq
      · exact (continuous_sys ..).comp (v.system.isometry_mul_right _ B).continuous
      · exact (v.system.isometry_mul_right _ D).continuous.comp (q.continuous_sys v)
    | ih y =>
      rw [Lat.mul_pt, sys_pt, sys_pt, sys_pt, Lat.mul_pt]
      exact congrArg (Lat.pt (A := C * D)) (lat_tensor p q x y)

end OAI.NumberTheory.Langlands.Port
