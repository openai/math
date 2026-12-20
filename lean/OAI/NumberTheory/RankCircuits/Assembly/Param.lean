module

public import OAI.NumberTheory.RankCircuits.SPD.Binary
public import OAI.NumberTheory.RankCircuits.Cash

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open Filter Real
open scoped Topology

@[ext] structure Param where
  h : ℝ
  v : ℝ
  θ : ℝ
  c : ℝ

namespace Param

def row (p : Param) := SPD.hv p.h p.v p.θ

def ofRow (row : SPD (Fin 2)) (c : ℝ) : Param := ⟨row.logH,row.logV,row.theta,c⟩

variable (r : ℝ)

def dsq (p q : Param) : ℝ := p.row.dsq q.row + r/2 * (q.c-p.c)^2

def ρ (p q : Param) : ℝ := √(dsq r p q)

def chord (p q : Param) (t : ℝ) : Param :=
  ofRow (p.row.chord q.row t) ((1-t)*p.c+t*q.c)

def J (p : Param) : ℝ := r * exp p.c * p.row.mat 0 0

/-- Own-frame vertical gain. -/
def L (p : Param) : ℝ := r * p.θ^2 * exp (p.v + p.c)

def shear (p : Param) (k : ℝ) : Param := {p with θ := p.θ + k}

def b := 1 + 2 / r

/-- Vertical unit of motion for gradient tests (metric speed √b). -/
def step (p : Param) (t : ℝ) := {p with v := p.v + t, c := p.c + 2*t/r}

/-- Basepoint at vertical level v. -/
def y (v : ℝ) : Param := ⟨0,v,0,0⟩

/-- Horizontal step for multiplier m from the basepoint. -/
def x (m v : ℝ) : Param := ⟨r/m,v,0,2/m⟩

@[simp]
theorem row_ofRow (row : SPD (Fin 2)) (c : ℝ) : (ofRow row c).row = row :=
  row.hv_coords

@[simp]
theorem ofRow_row (p : Param) : ofRow p.row p.c = p := by
  simp [ofRow, row]

variable (p q : Param)

@[simp] theorem dsq_self : dsq r p p = 0 := by simp [dsq]
@[simp] theorem ρ_self : ρ r p p = 0 := by simp [ρ]
@[simp] theorem dsq_shear (k) : dsq r (p.shear k) (q.shear k) = dsq r p q := by
  simp [dsq, row, shear, ← SPD.pull_shear_hv, SPD.dsq_pull]
@[simp] theorem ρ_shear (k) : ρ r (p.shear k) (q.shear k) = ρ r p q := by simp [ρ]
@[simp] theorem chord_zero : chord p q 0 = p := by simp [chord]
@[simp] theorem chord_one : chord p q 1 = q := by simp [chord]
@[simp] theorem shear_zero : shear p 0 = p := by simp [shear]
@[simp] theorem shear_shear (k l) : (p.shear k).shear l = p.shear (k+l) := by
  simp [shear, add_assoc]

theorem dsq_comm : dsq r p q = dsq r q p := by
  rw [dsq, dsq, SPD.dsq_comm]; cash

theorem ρ_comm : ρ r p q = ρ r q p := by rw [ρ,ρ,dsq_comm]

theorem ρ_nonneg : 0 ≤ ρ r p q := sqrt_nonneg _

theorem shear_row (k) : (p.shear k).row = p.row.pull (SPD.shear k) :=
  (SPD.pull_shear_hv ..).symm

theorem dsq_chord (s t) :
    dsq r (p.chord q s) (p.chord q t) = (t-s)^2 * dsq r p q := by
  rw [chord,chord,dsq,row_ofRow,row_ofRow,SPD.dsq_chord,dsq]
  simp only [ofRow]
  ring

theorem ρ_chord (s t) :
    ρ r (p.chord q s) (p.chord q t) = |t-s| * ρ r p q := by
  rw [ρ, dsq_chord, sqrt_mul (sq_nonneg _), sqrt_sq_eq_abs, ρ]

theorem chord_chord (s t u) :
    chord (p.chord q s) (p.chord q t) u = p.chord q ((1-u)*s+u*t) := by
  unfold chord
  rw [row_ofRow,row_ofRow,SPD.chord_chord]
  congr 1
  simp only [ofRow]
  ring

theorem eq_of_row {p q : Param} (h : p.row = q.row) (k : p.c = q.c) : p = q := by
  rw [← p.ofRow_row,h,k,ofRow_row]

theorem shear_chord (s k) :
    (p.chord q s).shear k = (p.shear k).chord (q.shear k) s :=
  eq_of_row (by simp only [chord, shear_row, row_ofRow, SPD.pull_chord]) rfl

theorem dsq_theta (h : p.θ = q.θ) :
    dsq r p q = (q.h-p.h)^2+(q.v-p.v)^2 + r/2*(q.c-p.c)^2 := by
  rw [dsq,row,row,h,SPD.dsq_hv]

theorem dsq_shear_le (k) :
    dsq r p (p.shear k) ≤ 2 * exp (p.v-p.h) * k^2 := by
  simpa [dsq,row,shear] using SPD.dsq_shear_le p.h p.v p.θ (p.θ+k)

theorem J_eq : J r p = r * exp (p.h+p.c) + L r p := by
  simp [J,L,row,SPD.mat_hv,exp_add]; cash

theorem J_zero (h : p.θ = 0) : J r p = r * exp (p.h+p.c) := by simp [J_eq,L,h]

section Positive

variable {R : ℝ} (hr : 0 < R) (p q : Param)
include hr

theorem b_pos : 0 < b R := by cash unfold [b]

theorem J_pos : 0 < J R p :=
  mul_pos (mul_pos hr (exp_pos _)) p.row.posDef.diag_pos

theorem L_nonneg : 0 ≤ L R p := by cash [exp_pos (p.v+p.c)] unfold [L]

theorem dsq_nonneg : 0 ≤ dsq R p q := by cash [p.row.dsq_nonneg q.row] unfold [dsq]

theorem sq_ρ : ρ R p q ^ 2 = dsq R p q := sq_sqrt (dsq_nonneg hr _ _)

theorem dsq_step (t) : dsq R p (step R p t) = b R * t^2 := by
  rw [dsq_theta]; swap; · rfl
  simp [step,b]
  cash

theorem dsq_xy (m v) : dsq R (x R m v) (y v) = b R * (R/m)^2 := by
  rw [dsq_theta]; swap; · rfl
  simp [x,y,b]
  cash

end Positive

/-- A cheap shear cost after an (arbitrarily long but fixed) diagonal detour. -/
theorem detour (k : ℝ) {e : ℝ} (he : 0 < e) :
    ∃ q : Param, p.θ = q.θ ∧ ρ r q (q.shear k) < e := by
  have h : Tendsto (fun v => 2 * exp v * k^2) atBot (𝓝 (2 * 0 * k^2)) :=
    (tendsto_exp_atBot.const_mul 2).mul_const _
  obtain ⟨v,hv⟩ := (h.eventually (gt_mem_nhds (a := e^2) (by cash))).exists
  let q : Param := ⟨0,v,p.θ,0⟩
  refine ⟨q,rfl,?_⟩
  apply (sqrt_lt' he).mpr
  apply lt_of_le_of_lt (dsq_shear_le ..)
  simpa [q] using hv

theorem exists_cheap (a : ℝ) {e : ℝ} (he : 0 < e) :
    ∃ p : Param, p.θ = a ∧ J r p < e := by
  have h : Tendsto (fun c => r * exp c * (SPD.hv 0 0 a).mat 0 0) atBot
      (𝓝 (r * 0 * (SPD.hv 0 0 a).mat 0 0)) :=
    (tendsto_exp_atBot.const_mul _).mul_const _
  obtain ⟨c,hc⟩ := (h.eventually (gt_mem_nhds (a := e) (by cash))).exists
  exact ⟨⟨0,0,a,c⟩,rfl,hc⟩
