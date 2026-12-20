module
public import OAI.NumberTheory.RankCircuits.EC.KPoly
public import OAI.NumberTheory.RankCircuits.EC.Coin
public import OAI.NumberTheory.RankCircuits.EC.Overhead

/-!
# Frobenius transport to jobs
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Job
open Polynomial

variable {E : Env} (J : Job E) {p : Nat.Primes}
  (clean : p ∉ E.bad) {V : FinEmb J.K p} {g : J.Gal}

local notation "w" => World.fin (Job.fin J V)
local notation "v" => World.v w
local notation "F" => Model.auto E.toModel (Job.act J g)
local notation "good" => Base.clean_good E.toBase p clean

variable [PlaceAPI]

include clean

lemma clean_upgrade {x} (hx : x ∈ J.S) (lt : v x < 1) : v x ≤ (p.val : ℝ)⁻¹ := by
  rw [World.v_fin,←J.fin_read V hx] at *
  exact PlaceAPI.unram_norm (J.clean_unram clean) V lt

lemma rho_clean_upgrade {P} (hp : P ∈ J.full) (lt : E.rho w P < 1) :
    E.rho w P ≤ (p.val : ℝ)⁻¹ := by
  rw [← E.v_param w lt] at *
  exact J.clean_upgrade clean (J.S.div_mem (J.x_mem hp) (J.y_mem hp)) lt

variable (hg : IsFrobenius V g)
include hg

omit clean [PlaceAPI] in
lemma froben_lt {x} (hx : x ∈ J.S) (le : v x ≤ 1) : v (J.act g x - x^p.val) < 1 := by
  rw [World.v_fin, ←J.fin_read V hx] at le
  rw [World.v_fin,map_sub,map_pow,←J.act_read g hx,J.fin_incl,←J.fin_read V hx]
  exact hg _ le

lemma froben_le {x} (hx : x ∈ J.S) (le : v x ≤ 1) :
    v (J.act g x - x^p.val) ≤ (p.val:ℝ)⁻¹ :=
  J.clean_upgrade clean (J.S.sub_mem (J.auto_mem _ hx) (J.S.pow_mem hx _))
    (J.froben_lt hg hx le)

lemma froben_isometry {x} (hx : x ∈ J.S) : v (J.act g x) = v x := by
  rw [World.v_fin,World.v_fin,←J.act_read g hx,J.fin_incl,←J.fin_read V hx,
    PlaceAPI.eq_frobeniusAt (J.clean_unram clean) hg]
  exact PlaceAPI.frobeniusAt_norm V _

lemma rho_froben {P} (hp : P ∈ J.full) : E.rho w (F P) = E.rho w P := by
  rcases eq_or_ne P 0 with rfl|pn
  · simp
  have fn : F P ≠ 0 := by simpa
  have hx : v (E.T.x (F P)) = v (E.T.x P) := by
    rw [E.auto_x]
    exact J.froben_isometry clean hg (J.x_mem hp)
  mist only [hx, E.rho_x w pn,E.rho_x w fn]

lemma reduce_froben {P} (hp : P ∈ J.full) :
    (good).reduce (J.fin V) (F P) = (good).frob ((good).reduce (J.fin V) P) := by
  have h := J.rho_froben clean hg hp
  rcases lt_or_eq_of_le (E.rho_le_one w P) with lt|eq
  · rw [((good).reduce_zero ..).mpr (h.trans_lt lt),((good).reduce_zero ..).mpr lt,map_zero]
  have fq := h.trans eq
  apply (good).fiber.ext
  · rw [(good).frob_zero,(good).reduce_zero,(good).reduce_zero,h]
  · have xp := (good).red_x _ eq
    have xf := (good).red_x _ fq
    rw [E.auto_x] at xf
    rw [(good).frob_x]
    exact (xf.eq_iff (xp.pow _)).mpr (J.froben_lt hg (J.x_mem hp) xp.bound)
  · have yp := (good).red_y _ eq
    have yf := (good).red_y _ fq
    rw [E.auto_y] at yf
    rw [(good).frob_y]
    exact (yf.eq_iff (yp.pow _)).mpr (J.froben_lt hg (J.y_mem hp) yp.bound)

lemma froben_char {P} (hp : P ∈ J.full) :
    E.rho w (F (F P) - E.tr p • F P + p.val • P) ≤ (p.val:ℝ)⁻¹ := by
  have hf := (J.auto_full (J.act g)).mpr hp
  apply J.rho_clean_upgrade clean (J.full.add_mem (J.full.sub_mem
    ((J.auto_full _).mpr hf) (J.full.zsmul_mem hf _)) (J.full.nsmul_mem hp _))
  rw [←(good).reduce_zero,map_add,map_sub,map_zsmul,map_nsmul,
    J.reduce_froben clean hg hf, J.reduce_froben clean hg hp]
  exact (good).frob_char _

lemma froben_char_grid {P} (hp : P ∈ grid J.fullN) :
    F (F P) - E.tr p • F P + p.val • P = 0 := by
  by_contra ne
  have hf := (E.auto_grid (J.act g)).mpr hp
  have h := J.froben_char clean hg (E.grid_level _ hp)
  rw [E.rho_grid_unit _ (J.clean_unit _ clean)
    ((grid _).add_mem ((grid _).sub_mem ((E.auto_grid _).mpr hf)
      ((grid _).zsmul_mem hf _)) ((grid _).nsmul_mem hp _)) ne] at h
  exact h.not_gt (inv_lt_one_of_one_lt₀ (by exact_mod_cast p.prop.one_lt))

omit clean hg [PlaceAPI] in
lemma v_coeff_map (V : FinEmb J.K p) (A : ℤ[X]) (n : ℕ) :
    (World.fin (J.fin V)).v ((A.map (Int.castRingHom ℂ)).coeff n) ≤ 1 := by
  rw [coeff_map,Int.coe_castRingHom]
  mist only

omit clean hg [PlaceAPI] in
lemma eval_mem_int {x} (hx : x ∈ J.S) (A : ℤ[X]) :
    (A.map (Int.castRingHom ℂ)).eval x ∈ J.S := by
  induction A using Polynomial.induction_on' with
  | add A B i j => simpa using J.S.add_mem i j
  | monomial n z => simpa using J.S.mul_mem (J.S.intCast_mem z) (J.S.pow_mem hx n)

lemma froben_poly (r m : ℤ) :
    let d := (r^2 + E.tr p*r*m + p.val*m^2).toNat
    ∃ A B : ℂ[X], A.natDegree ≤ d ∧ B.natDegree ≤ d ∧
      (∀ n, v (A.coeff n) ≤ 1) ∧ (∀ n, v (B.coeff n) ≤ 1) ∧
      ∀ P ∈ grid J.fullN, ∀ Q, Q = r • P + m • F P → P ≠ 0 → Q ≠ 0 →
        v (B.eval (E.T.x P)) = 1 ∧
        v (E.T.x Q * B.eval (E.T.x P) - A.eval (E.T.x P)) ≤ (p.val:ℝ)⁻¹ := by
  obtain ⟨A,B,ad,bd,rep⟩ := (good).rep_int r m
  refine ⟨A.map _,B.map _,natDegree_map_le.trans ad,natDegree_map_le.trans bd,
    J.v_coeff_map V A,J.v_coeff_map V B,?_⟩
  intro P hp Q eq pn qn
  have hq : Q ∈ grid J.fullN := eq.symm ▸ (grid _).add_mem ((grid _).zsmul_mem hp _)
    ((grid _).zsmul_mem ((E.auto_grid _).mpr hp) _)
  have p1 := E.rho_grid_unit w (J.clean_unit _ clean) hp pn
  have q1 := E.rho_grid_unit w (J.clean_unit _ clean) hq qn
  have xp := (good).red_x _ p1
  have xq := (good).red_x _ q1
  have fq := ((good).reduce_ne ..).mpr q1
  have pf := E.grid_level _ hp

  have lift := rep.eval (((good).reduce_ne ..).mpr p1)
  have eq' := congrArg ((good).reduce (J.fin V)) eq
  rw [map_add,map_zsmul,map_zsmul,J.reduce_froben clean hg pf] at eq'
  rw [←eq'] at lift
  refine ⟨(xp.eval B).unit.mp (lift.zero.not.mpr fq), ?_⟩
  have px := J.x_mem pf
  apply J.clean_upgrade clean (J.S.sub_mem
    (J.S.mul_mem (J.x_mem (E.grid_level _ hq)) (J.eval_mem_int px B))
    (J.eval_mem_int px A))
  exact ((xq.mul (xp.eval B)).eq_iff (xp.eval A)).mp (lift.x fq).symm

end OAI.NumberTheory.RankCircuits.EC.Job
