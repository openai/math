module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Loop.RingBit
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.ReefDFT
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Orienting a loop: indices, stepping and metric
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

/-- An embedding and circular order. -/
structure Azimuth (n : ℕ) where
  pos : Loop n →* ℂ
  inj : Function.Injective pos

namespace Azimuth

open ReefDFT
open scoped Real
variable {n : ℕ} (p : Azimuth n)

def sub {m : ℕ} (h : m ≤ n) : Azimuth m where
  pos := p.pos.comp (Loop.inc h)
  inj := p.inj.comp (Loop.inc_inj h)

lemma exists_phase (x : Loop n) : ∃ j : Fin (2^n), phase (2^n) j = p.pos x := by
  obtain ⟨j,hj,e⟩ := (prim (n := 2^n) (by positivity)).eq_pow_of_pow_eq_one (ξ := p.pos x)
    (by rw [← map_pow]; convert! map_one p.pos; rw [← Loop.card, pow_card_eq_one'])
  exact ⟨⟨j,hj⟩,e⟩

def index : Loop n ≃ Fin (2^n) :=
  Equiv.ofBijective (fun x => (p.exists_phase x).choose) <|
    (Nat.bijective_iff_injective_and_card _).mpr ⟨fun x y h =>
      p.inj <| (p.exists_phase x).choose_spec.symm.trans (by
        dsimp only at h; rw [h]; exact (p.exists_phase y).choose_spec),
      by simp⟩

lemma phase_index (x) : phase (2^n) (p.index x) = p.pos x :=
  (p.exists_phase x).choose_spec

lemma norm_pos (x) : ‖p.pos x‖ = 1 := by
  rw [← phase_index, norm_phase]

def step : Loop n := p.index.symm (1 : Fin _)

private lemma phase_mod (j : ℕ) : phase (2^n) (j % (2^n)) = phase (2^n) j := by
  simpa only [phase, (prim (by positivity : 0 < 2^n)).eq_orderOf.symm] using
    pow_mod_orderOf (gen (2^n)) j

lemma pos_step : p.pos p.step = gen (2^n) := by
  rw [step, ← phase_index, Equiv.apply_symm_apply]
  change phase _ (1 % _) = _
  rw [phase_mod, phase, pow_one]

lemma step_index (x) : p.step ^ (p.index x).val = x :=
  p.inj (by rw [map_pow, pos_step]; exact p.phase_index x)

lemma index_step (j : ℕ) :
    (p.index (p.step ^ j)).val = j % (2^n) :=
  (prim (by positivity)).pow_inj (p.index _).isLt (Nat.mod_lt _ (by positivity)) (by
    change phase _ _ = phase _ _
    rw [phase_index, map_pow, pos_step, phase_mod, phase])

lemma index_mul (x y) :
    (p.index (x*y)).val = ((p.index x).val + (p.index y).val) % (2^n) := by
  rw [← index_step, pow_add, step_index, step_index]

lemma grow {m : ℕ} (h : m ≤ n) (x : Loop m) :
    (p.index (Loop.inc h x)).val = ((p.sub h).index x).val * 2^(n-m) := by
  set i := (p.sub h).index x
  have fac : (2:ℕ)^m * 2^(n-m) = 2^n := by rw [← pow_add, Nat.add_sub_of_le h]
  apply (prim (by positivity)).pow_inj (p.index _).isLt
  · rw [← fac]
    exact Nat.mul_lt_mul_of_pos_right i.isLt (by positivity)
  change phase _ _ = phase _ _
  rw [phase_index]
  change (p.sub h).pos x = _
  rw [← phase_index]
  change phase (2^m) i = _
  rw [← fac]
  unfold phase gen
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  push_cast; congr 1; field_simp

private lemma step_dist {j : ℕ} (hj : 2*j ≤ 2^n) :
    (j:ℝ) ≤ 2^n * ‖p.pos (p.step^j) - 1‖ := by
  let t := 2 * (j:ℝ) / 2^n
  have t0 : 0 ≤ t := by unfold t; positivity
  have t1 : t ≤ 1 := by
    unfold t; rw [div_le_one (by positivity)]; exact_mod_cast hj
  have h : p.pos (p.step^j) = Complex.exp (Complex.I * (↑(π * t) : ℂ)) := by
    rw [map_pow,pos_step,gen,← Complex.exp_nat_mul]
    unfold t
    push_cast; congr 1; ring
  rw [h, Complex.norm_exp_I_mul_ofReal_sub_one, mul_div_right_comm, Real.norm_eq_abs,
    ← div_le_iff₀' (by positivity)]
  have jt : (j:ℝ) / 2^n = t/2 := by unfold t; ring
  rw [jt]
  refine le_trans ?_ (le_abs_self _)
  linarith [Real.le_sin_mul t0 t1]

lemma dist_eq (x y) : dist (p.pos x) (p.pos y) = ‖p.pos (x/y) - 1‖ := by
  rw [← mul_one ‖p.pos (x/y) - 1‖, ← p.norm_pos y, ← norm_mul, sub_mul, ← map_mul,
    div_mul_cancel, one_mul, dist_eq_norm]

lemma walk (x) :
    ∃ j : ℕ, (x = p.step^j ∨ x⁻¹ = p.step^j) ∧ (j:ℝ) ≤ 2^n * ‖p.pos x - 1‖ := by
  set i := (p.index x).val
  have e : p.step^i = x := p.step_index x
  by_cases h : 2*i ≤ 2^n
  · exact ⟨i,.inl e.symm,by simpa only [e] using p.step_dist h⟩
  set j := 2^n - i
  have e' : x⁻¹ = p.step^j := by
    rw [inv_eq_of_mul_eq_one_right (show x * p.step^j = 1 from by
      nth_rw 1 [← e]
      rw [← pow_add, show i+j = 2^n from Nat.add_sub_of_le (p.index x).isLt.le,
        ← Loop.card, pow_card_eq_one'])]
  have : ‖p.pos x - 1‖ = ‖p.pos (p.step^j) - 1‖ := by
    simpa only [dist_eq, div_one, one_div,e'] using dist_comm (p.pos x) (p.pos 1)
  exact ⟨j,.inr e',by rw [this]; exact p.step_dist (by omega)⟩

lemma sep {x y} (h : 2^n * dist (p.pos x) (p.pos y) < 1) : x = y := by
  obtain ⟨j,e,hj⟩ := p.walk (x/y)
  rw [dist_eq] at h
  have j0 : j < 1 := by exact_mod_cast hj.trans_lt h
  simp [Nat.lt_one_iff.mp j0, div_eq_one] at e
  exact e.elim id Eq.symm
end Azimuth
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
