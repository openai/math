module
public import OAI.NumberTheory.RankCircuits.EC.Bichar
public import OAI.NumberTheory.RankCircuits.EC.Monomial
public import OAI.NumberTheory.RankCircuits.EC.Torus
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Theta phases and the finite Fourier pairing
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

attribute [scoped expand_bichar] Bichar.zero_left Bichar.zero_right Bichar.add_left Bichar.add_right
  Bichar.sub_left Bichar.sub_right Bichar.neg_left Bichar.neg_right Bichar.nsmul_left Bichar.nsmul_right
  Bichar.zsmul_left Bichar.zsmul_right Bichar.sum_left Bichar.sum_right

/-- A Hamel projection onto rational vectors. -/
structure Hamel where
  proj : Z →+ Z
  period : ∀ z, pr z = 0 → proj z = z
  tors : ∀ z, ∃ n : ℕ, 0 < n ∧ pr (n • proj z) = 0

lemma hamel_exists : Nonempty Hamel := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℚ (show (1:ℝ) ≠ 0 from one_ne_zero)
  let g : Z →+ Z := {
    toFun z := Z.mk (f (Z.u z)) (f (Z.v z))
    map_zero' := by simp
    map_add' := by intros; ext <;> simp
  }
  refine ⟨g, ?_, ?_⟩
  · intro z hz
    obtain ⟨i,j,rfl⟩ := (pr_eq_zero_iff z).mp hz
    have hh (a : ℤ) : f a = a := by
      simpa [hf] using map_zsmul f a (1 : ℝ)
    simp [g, hh]
  · intro z
    change ∃ n : ℕ, 0 < n ∧ pr (n • Z.mk (f (Z.u z)) (f (Z.v z))) = 0
    generalize f (Z.u z) = a, f (Z.v z) = b
    refine ⟨a.den * b.den, Nat.mul_pos a.den_pos b.den_pos, ?_⟩
    rw [pr_eq_zero_iff]
    refine ⟨a.num * b.den, a.den * b.num, ?_⟩
    have ha := congrArg (fun t : ℚ ↦ (t : ℝ)) a.den_mul_eq_num
    have hb := congrArg (fun t : ℚ ↦ (t : ℝ)) b.den_mul_eq_num
    push_cast at ha hb
    ext <;> simp [← ha, ← hb] <;> ring

def bar : Z →+ Z := hamel_exists.some.proj

lemma bar_period {z} (hz : pr z = 0) : bar z = z :=
  hamel_exists.some.period z hz

lemma bar_tors (z) : ∃ n : ℕ, 0 < n ∧ pr (n • bar z) = 0 :=
  hamel_exists.some.tors z

lemma bar_grid {z : Z} {n : ℕ} (hn : n ≠ 0) (hz : pr z ∈ grid n) : bar z = z := by
  rw [mem_grid, ← map_nsmul] at hz
  rw [← smul_right_inj hn, ← map_nsmul, bar_period hz]

@[simp] lemma bar_bar (z) : bar (bar z) = bar z := by
  obtain ⟨n, hn, e⟩ := bar_tors z
  rw [← smul_right_inj hn.ne', ← map_nsmul, bar_period e]

/-- exp(π i x) -/
def turn : AddChar ℝ ℂ where
  toFun x := Complex.exp ((x : ℂ) * (Real.pi * Complex.I))
  map_zero_eq_one' := by simp
  map_add_eq_mul' := by simp [add_mul, Complex.exp_add]

lemma turn_one : turn 1 = -1 := by simp [turn]

lemma turn_ne (x) : turn x ≠ 0 := Complex.exp_ne_zero _

lemma turn_sq (x) : turn x ^ 2 = 1 ↔ ∃ n : ℤ, x = n := by
  rw [sq, ← AddChar.map_add_eq_mul]
  simp only [turn, AddChar.coe_mk, Complex.exp_eq_one_iff]

  refine exists_congr fun n ↦ ?_
  push_cast
  have hp : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  rw [show ((x : ℂ) + x) * (Real.pi * Complex.I) =
    x * (2 * Real.pi * Complex.I) by ring, mul_left_inj' hp]
  norm_cast

def Z.area (x y : Z) : ℝ := u x * v y - v x * u y

/-- Alternating phase. -/
def phase : Bichar Z ℂ where
  toFun x y := turn (Z.area (bar x) (bar y))
  nz _ _ := turn_ne _
  left x y z := by
    rw [← AddChar.map_add_eq_mul]
    congr 1; simp only [map_add, Z.area]; ring
  right x y z := by
    rw [← AddChar.map_add_eq_mul]
    congr 1; simp only [map_add, Z.area]; ring

lemma phase_def (x y) : phase x y = turn (Z.area (bar x) (bar y)) := rfl

@[simp] lemma phase_self (x) : phase x x = 1 := by
  simp [phase_def, Z.area, mul_comm, AddChar.map_zero_eq_one]

lemma phase_swap (x y) : phase x y = (phase y x)⁻¹ :=
  phase.swap_of_alternating phase_self x y

@[simp] lemma phase_bar_left (x y) : phase (bar x) y = phase x y := by simp [phase_def]
@[simp] lemma phase_bar_right (x y) : phase x (bar y) = phase x y := by simp [phase_def]

lemma phase_sq_period {x y} (hx : pr x = 0) (hy : pr y = 0) : phase x y ^ 2 = 1 := by
  rw [phase_def, bar_period hx, bar_period hy, turn_sq]
  obtain ⟨i,j,rfl⟩ := (pr_eq_zero_iff _).mp hx
  obtain ⟨k,l,rfl⟩ := (pr_eq_zero_iff _).mp hy
  exact ⟨i*l-j*k, by simp [Z.area]⟩

lemma bar_period_of_phase (x) (h : ∀ y, pr y = 0 → phase x y ^ 2 = 1) : pr (bar x) = 0 := by
  have a (i j : ℤ) : ∃ k : ℤ, Z.u (bar x) * j - Z.v (bar x) * i = k := by
    specialize h _ (period i j)
    rw [phase_def, bar_period (period i j), turn_sq] at h
    exact h
  obtain ⟨i,hi⟩ := a 0 1
  obtain ⟨j,hj⟩ := a (-1) 0
  simp at hi hj
  exact (pr_eq_zero_iff _).mpr ⟨i,j,Z.ext hi hj⟩

lemma phase_pow_one {x y} {m n : ℕ} (hx : pr (m • bar x) = 0) (hy : pr (n • bar y) = 0) :
    phase x y ^ (n*m*2) = 1 := by
  simpa only [phase.nsmul_left, phase.nsmul_right, phase_bar_left, phase_bar_right, pow_mul]
    using phase_sq_period hx hy

lemma phase_tors (x y) : ∃ n : ℕ, 0 < n ∧ phase x y ^ n = 1 := by
  obtain ⟨m,hm,hx⟩ := bar_tors x
  obtain ⟨n,hn,hy⟩ := bar_tors y
  exact ⟨_,by positivity,phase_pow_one hx hy⟩

namespace Grid

def up {n} (x : Grid n) : Z := Pt.up x

@[simp] lemma pr_up {n} (x : Grid n) : pr x.up = (x : Pt) := EC.pr_up x

variable {n : ℕ}

lemma phase_sq_congr_left {x x' t : Z} (h : pr x = pr x') (ht : pr t ∈ grid n) :
    phase x t ^ (n*2) = phase x' t ^ (n*2) := by
  have a : phase (x-x') (n • t) ^ 2 = 1 :=
    phase_sq_period (by rw [map_sub,h,sub_self]) (by rw [map_nsmul]; exact ht)
  rw [phase.nsmul_right, ← pow_mul, phase.sub_left, div_pow] at a
  exact (div_eq_one_iff_eq (pow_ne_zero _ (phase.ne_zero _ _))).mp a

lemma phase_sq_congr_right {x x' t : Z} (h : pr x = pr x') (ht : pr t ∈ grid n) :
    phase t x ^ (n*2) = phase t x' ^ (n*2) := by
  rw [phase_swap t x, phase_swap t x', inv_pow, inv_pow, phase_sq_congr_left h ht]

lemma up_mem (x : Grid n) : pr x.up ∈ grid n := by rw [pr_up]; exact x.property

/-- Fourier pairing, argument 1 spectral, argument 2 spatial. -/
def chi (n : ℕ) : Bichar (Grid n) ℂ where
  toFun x t := phase t.up x.up ^ (n*2)
  nz _ _ := pow_ne_zero _ (phase.ne_zero _ _)
  left x y z := by
    rw [← mul_pow, ← phase.add_right]
    exact phase_sq_congr_right (by simp) z.up_mem
  right x y z := by
    rw [← mul_pow, ← phase.add_left]
    exact phase_sq_congr_left (by simp) x.up_mem

lemma chi_def (x t : Grid n) : chi n x t = phase t.up x.up ^ (n*2) := rfl

lemma chi_eq {x t : Grid n} {z w : Z} (hz : pr z = (x : Pt)) (hw : pr w = (t : Pt)) :
    chi n x t = phase w z ^ (n*2) := by
  rw [chi_def, phase_sq_congr_left ((pr_up t).trans hw.symm) x.up_mem]
  exact phase_sq_congr_right ((pr_up x).trans hz.symm) (by rw [hw]; exact t.property)

@[simp] lemma chi_self (x : Grid n) : chi n x x = 1 := by simp [chi_def]

lemma chi_swap (x t : Grid n) : chi n x t = (chi n t x)⁻¹ :=
  (chi n).swap_of_alternating chi_self x t

lemma chi_pow (x t : Grid n) : chi n x t ^ n = 1 := by
  rw [← (chi n).nsmul_left, x.killed, Bichar.zero_left]

lemma perfect (n : ℕ) [NeZero n] : (chi n).Perfect where
  self := chi_self
  detect x h := by
    apply Subtype.ext
    change (x : Pt) = 0
    rw [← pr_up, ← bar_grid (NeZero.ne n) x.up_mem]
    apply bar_period_of_phase
    intro y hy
    let z := (n : ℚ)⁻¹ • y
    have hz : n • z = y := by
      rw [← Nat.cast_smul_eq_nsmul ℚ]
      exact smul_inv_smul₀ (by exact_mod_cast NeZero.ne n) y
    let t : Grid n := ⟨pr z, mem_grid.mpr (by rw [← map_nsmul, hz, hy])⟩
    rw [← hz, phase.nsmul_right, ← pow_mul,
      ← chi_eq (x := t) rfl (pr_up x), chi_swap t x, h, inv_one]

end Grid

end OAI.NumberTheory.RankCircuits.EC
