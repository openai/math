module
public import OAI.NumberTheory.RankCircuits.EC.CoeffField

/-!
# Integral detector

Construct a section whose ratio against `X` pulled along the level
is an eigenfunction for translations. Use auxiliary 2-torsion
to ensure a unit against all vertical labels of interest.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Job.Detector

variable {E : Env} (J : Job E) (x : Grid J.d)

lemma exists_tau : ∃ z, pr z ∈ grid 2 ∧ pr z ≠ 0 := by
  obtain ⟨P,h⟩ := exists_order 2 (by decide)
  obtain ⟨z,rfl⟩ := pr_surjective P
  exact ⟨z, by rw [mem_grid,←h,addOrderOf_nsmul_eq_zero],
    fun e => by simp [e] at h⟩

def tau : Z := exists_tau.choose

lemma grid_tau : pr tau ∈ grid 2 := exists_tau.choose_spec.1
lemma tau_ne : pr tau ≠ 0 := exists_tau.choose_spec.2

lemma tau_full : pr tau ∈ J.full := E.grid_level _ (grid_mono
  (dvd_mul_of_dvd_left (by decide : 2 ∣ 32) _) grid_tau)

lemma x_full : pr x.up ∈ J.full :=
  E.grid_level _ (grid_mono (J.d_dvd.trans J.main_dvd) x.up_mem)

def W (y : Z) : ℂ :=
  (E.T.psi (x.up + tau) (J.d • y) * E.T.psi (-tau) (J.d • y)) *
    phase (-(J.d • x.up)) y ^ 2

abbrev deg : ℕ := 2*J.d^2

def detect (y : Z) := W J x y / E.T.X (J.d • y)

lemma shift (t : Grid J.d) (y) :
    detect J x (t.up+y) = Grid.chi J.d x t * detect J x y := by
  have h : pr (J.d • t.up) = 0 := by rw [map_nsmul]; exact t.up_mem
  unfold detect W
  rw [smul_add,E.T.psi_period h,E.T.psi_period h,E.T.sec_X.per h,phase.add_right,
    phase.neg_left,phase.nsmul_left,phase_swap x.up t.up,Grid.chi_def,pow_mul]
  mon_eq

lemma W_sec : E.T.Sec (deg J) 0 (W J x) := by
  have h : pr (-(J.d • x.up)) = 0 := by
    rw [map_neg,map_nsmul,mem_grid.mp x.up_mem,neg_zero]
  exact ((((E.T.sec_psi _).mul (E.T.sec_psi _)).pull_nat J.d).mul
    (E.T.sec_phase_sq h)).adjust
      (by unfold deg; push_cast; ring) (by simp)

lemma W_mem {y} (h : pr y ∈ J.full) : W J x y ∈ J.S := by
  have hd : pr (J.d • y) ∈ J.full := by rw [map_nsmul]; exact J.full.nsmul_mem h _
  exact J.S.mul_mem (J.S.mul_mem
      (J.psi_mem (by rw [map_add]; exact J.full.add_mem (x_full J x) (tau_full J)) hd)
      (J.psi_mem (by rw [map_neg]; exact J.full.neg_mem (tau_full J)) hd))
    (J.S.pow_mem (J.phase_mem (by
      rw [map_neg,map_nsmul]
      exact J.full.neg_mem (J.full.nsmul_mem (x_full J x) _)) h) _)

lemma detect_mem {y} (h : pr y ∈ J.full) : detect J x y ∈ J.S :=
  J.S.div_mem (W_mem J x h) (X_mem J (by rw [map_nsmul]; exact J.full.nsmul_mem h _))

variable (e : ℂ ≃+* Cp E.ell)
local notation "w" => World.fin e
local notation "v" => World.v w

lemma W_v (y) :
    v (W J x y) / E.weight w (deg J) 0 y =
      E.delta w (J.d • pr y + (pr x.up + pr tau)) * E.delta w (J.d • pr y + -pr tau) := by
  have b := torsion_of_grid grid_tau
  have a := (torsion_of_grid x.up_mem).add b
  rw [W,map_mul,map_pow,World.v_phase,one_pow,mul_one,map_mul,E.v_psi,E.v_psi,
    map_add,map_neg,map_nsmul,E.logN_add_tors w _ a,E.logN_add_tors w _ b.neg,
    E.logN_nsmul,E.weight_zero,deg]
  push_cast
  rw [div_eq_iff (by positivity),mul_mul_mul_comm,←Real.exp_add]
  ring_nf

lemma W_bound (y) : v (W J x y) / E.weight w (deg J) 0 y ≤ 1 := by
  rw [W_v]
  mist only [E.slack_good e E.ell_good]

lemma X_unit {z} (h : pr z ∈ E.seed) : v (E.T.X z) = 1 := by
  have xb := E.X_bounds w z
  dsimp only at xb
  mist only [E.fin_seed e _ h, E.slack_good e E.ell_good, E.metric w z,
    E.ell_seed e _ h, xb]

lemma weight_unit {y} (h : pr y ∈ E.level J.d) :
    E.weight w (deg J) 0 y = 1 := by
  rw [E.weight_zero,E.logN_fin e h,mul_zero,Real.exp_zero]

lemma detect_unit {y} (h : pr y ∈ E.level J.d) : v (detect J x y) = 1 := by
  rw [detect,map_div₀,X_unit e (by rw [map_nsmul]; exact h),div_one]
  have vb := E.rho_grid_unit w ((World.v_nat_unit e 2).mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) ((by decide : 2 < 11).trans_le E.ell_large)))
    grid_tau tau_ne
  have a := E.rho_nsmul_le w J.d (pr x.up + pr tau)
  have db : J.d • pr tau = pr tau := by
    obtain ⟨k,hk⟩ := J.d_odd
    rw [hk,add_smul,mul_comm,mul_smul,mem_grid.mp grid_tau,smul_zero,one_smul,zero_add]
  rw [smul_add,mem_grid.mp x.up_mem,db,zero_add,vb] at a
  mist only [vb,a, W_v J x e y,weight_unit J e h,E.slack_good e E.ell_good,
    E.ell_seed e (J.d • pr y) h]

lemma mon_bound (i : Weight (deg J)) {y} (h : pr y ∈ E.level J.d) :
    v (E.T.mon (deg J) i y / E.T.X (J.d • y)) ≤ 1 := by
  rw [map_div₀,X_unit e (by rw [map_nsmul]; exact h),div_one]
  simpa only [one_pow, one_mul, E.slack_good e E.ell_good,weight_unit J e h] using E.mon_bound w i.property y

end OAI.NumberTheory.RankCircuits.EC.Job.Detector
