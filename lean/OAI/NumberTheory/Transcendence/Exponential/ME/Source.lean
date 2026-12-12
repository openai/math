module

public import OAI.NumberTheory.Transcendence.Exponential.ME.Transfer
public import OAI.NumberTheory.Transcendence.Exponential.ME.Arc
public import OAI.NumberTheory.Transcendence.Shared.ConjugateSiegel

/-! # Arithmetic at the source

For fixed a, and candidate algebraic approximation κ to exp(a)/θ
of bounded degree and within-budget height, construct a small integral
solution to the source equations.

The entries are controlled at every conjugate and we exhibit a single
integer denominator for the whole matrix. Hence the elementary Siegel
lemma applies.

This file also connects the implication steps for the Auxiliary and
Tate separation results. The numerical parameter inequalities are
handled separately.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.ME

open Filter

/-- Degree, house and denominator bound. -/
structure HouseDen (a : qbar) (d : ℕ) (A : ℝ) : Prop where
  degree : (minpoly ℚ a).natDegree ≤ d
  one_le : 1 ≤ A
  house (σ : GQ) : ‖σ a‖ ≤ A
  den : ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ A ∧ IsIntegral ℤ ((m : qbar) * a)

structure HeightInput : Prop where
  nonneg (a : qbar) : 0 ≤ Arith.height a
  bound (a : qbar) (d : ℕ) (hd : (minpoly ℚ a).natDegree ≤ d)
    (b : ℝ) (hb : Arith.height a ≤ b) : HouseDen a d (Real.exp ((d+1 : ℝ)*b))

lemma HeightInput.fixed (h : HeightInput) (a : qbar) :
    ∃ d : ℕ, 0 < d ∧ ∃ A, HouseDen a d A :=
  ⟨_, Nat.succ_pos _, _, h.bound a _ (Nat.le_succ _) _ le_rfl⟩

lemma integral_power {x : qbar} {m : ℕ} (h : IsIntegral ℤ ((m : qbar) * x))
    {l n : ℕ} (hn : n ≤ l) :
    IsIntegral ℤ ((m : qbar)^l * x^n) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm, pow_add, mul_assoc, ← mul_pow]
  exact ((isIntegral_natCast m).pow k).mul (h.pow n)

namespace Param

variable (p : Param) {a κ : qbar}

lemma integral_entry (u : p.Row) (v : p.Var) {m n : ℕ}
    (ha : IsIntegral ℤ ((m : qbar) * a)) (hκ : IsIntegral ℤ ((n : qbar) * κ)) :
    IsIntegral ℤ ((n^p.D * (m:qbar)^p.L) * p.entry a κ u v) := by
  unfold entry
  rw [← mul_assoc, mul_mul_mul_comm ((n:qbar)^p.D)]
  apply IsIntegral.mul _ (isIntegral_intCast _)
  apply IsIntegral.mul (integral_power hκ (frequency_le _))
  unfold sourceJet
  rw [Finset.mul_sum]
  apply IsIntegral.sum
  intro j hj
  rw [mul_left_comm]
  exact ((isIntegral_natCast _).mul (isIntegral_natCast _)).mul
    (integral_power ha ((Nat.sub_le _ _).trans v.2.isLt.le))

lemma norm_qbar_intCast (z : ℤ) : ‖(z : qbar)‖ = |(z : ℝ)| := by
  change ‖qbar.val _‖ = _
  rw [map_intCast, Complex.norm_intCast]

lemma norm_qbar_natCast (n : ℕ) : ‖(n : qbar)‖ = (n : ℝ) := by
  change ‖qbar.val _‖ = _
  rw [map_natCast, Complex.norm_natCast]

def jetBound (A : ℝ) : ℝ :=
  p.L * (2^p.L * ((p.src + 1 : ℝ)^p.L * (p.D + 1 : ℝ)^p.src) * A^p.L)

lemma norm_sourceJet_le {A : ℝ} (hA : 1 ≤ A) (ha : ‖a‖ ≤ A)
    {s n i : ℕ} (hs : s < p.src) (hn : n ≤ p.D) (hi : i < p.L) :
    ‖sourceJet a s n i‖ ≤ p.jetBound A := by
  unfold sourceJet jetBound
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (show (Finset.range (i+1)).card ≤ p.L from by
      rwa [Finset.card_range])) (by positivity))
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply norm_sum_le_of_le
  intro j hj
  have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [norm_mul, norm_mul, norm_qbar_natCast, norm_qbar_natCast, norm_pow]
  grw [ha]
  gcongr
  · exact_mod_cast (Nat.choose_le_two_pow i j).trans (Nat.pow_le_pow_right (by decide) hi.le)
  · exact_mod_cast jet_le hs.le hn (hj'.trans hi.le)
  · omega

def entryBound (A K : ℝ) : ℝ :=
  (K^p.D * A^p.L) *
    (K^p.D * p.jetBound A * (p.outer (p.D+1) * 2^p.M))

lemma norm_entry_le (u : p.Row) (v : p.Var) {m n : ℕ} {A K : ℝ}
    (hA : 1 ≤ A) (hK : 1 ≤ K)
    (hm : (m:ℝ) ≤ A) (hn : (n:ℝ) ≤ K) (ha : ‖a‖ ≤ A) (hκ : ‖κ‖ ≤ K) :
    ‖(n^p.D * (m:qbar)^p.L) * p.entry a κ u v‖ ≤ p.entryBound A K := by
  unfold entry entryBound
  rw [norm_mul, norm_mul, norm_mul, norm_mul]
  simp_rw [norm_pow, norm_qbar_natCast, norm_qbar_intCast]
  have hf : frequency v.1.1 ≤ p.D := frequency_le _
  have : 0 ≤ p.jetBound A := by unfold jetBound; positivity
  grw [hκ]
  gcongr
  · exact p.norm_sourceJet_le hA ha u.1.isLt hf v.2.isLt
  · apply (v.1.abs_coeff_cuspSeries_le u.2.2 _).trans
    unfold outer D
    gcongr
    · norm_num
    · exact u.2.1.isLt.le

def nvar := p.ncol * p.L
def nrow := p.src * (p.M * (p.D + 1))

def CountCondition (da dk : ℕ) (A K : ℝ) : Prop :=
  (4 * (p.nvar * (p.entryBound A K * p.size)) + 1) ^ (2 * (p.nrow * (da * dk))) <
    p.size ^ p.nvar

lemma source_exists {A K : ℝ} {da dk : ℕ} (ha : HouseDen a da A) (hκ : HouseDen κ dk K)
    (hc : p.CountCondition da dk A K) :
    ∃ P, p.Source a κ P := by
  obtain ⟨m, hm0, hm, hma⟩ := ha.den
  obtain ⟨n, hn0, hn, hnκ⟩ := hκ.den
  let d : qbar := n^p.D * (m:qbar)^p.L
  have nea : (m:qbar) ≠ 0 := by exact_mod_cast hm0.ne'
  have nek : (n:qbar) ≠ 0 := by exact_mod_cast hn0.ne'
  have dne : d ≠ 0 := mul_ne_zero (pow_ne_zero _ nek) (pow_ne_zero _ nea)
  let F (u : p.Row) (v : p.Var) : qbar := d * p.entry a κ u v
  have mapF (σ : GQ) u v : σ (F u v) = d * p.entry (σ a) (σ κ) u v := by
    have he : σ (p.entry a κ u v) = _ :=
      p.map_entry σ.toAlgHom.toRingHom a κ u v
    unfold F d
    rw [map_mul, he]
    simp
  let x : Bool → qbar := fun b => if b then a else κ
  obtain ⟨g,hg⟩ := Shared.exists_galois_list x (da * dk) (by
    simpa [x] using Nat.mul_le_mul ha.degree hκ.degree)
  have hlist (u : p.Row) : ∃ g : Fin (da*dk) → GQ,
      ∀ σ : GQ, ∃ j, ∀ v, σ (F u v) = g j (F u v) := by
    refine ⟨g, fun σ => ?_⟩
    obtain ⟨j, hj⟩ := hg σ
    refine ⟨j, fun v => ?_⟩
    rw [mapF, mapF, show σ a = g j a from hj true, show σ κ = g j κ from hj false]
  obtain ⟨P, hP, hb, hv⟩ := Shared.conjugate_siegel (A := p.entryBound A K) (B := p.size)
    F (fun u v => p.integral_entry _ _ hma hnκ) hlist (by
      have h1 := ha.one_le
      have h2 := hκ.one_le
      unfold entryBound outer jetBound
      positivity) (Real.exp_pos _).le (fun u v σ => by
        rw [mapF]
        exact p.norm_entry_le u v ha.one_le hκ.one_le hm hn (ha.house σ) (hκ.house σ)) (by
      simpa [CountCondition, Var, Row, Col, nrow, nvar, ncol] using hc)
  refine ⟨P, hP, hb, fun u => ?_⟩
  have h : ∑ v, p.entry a κ u v * P v = 0 := by
    have := hv u
    unfold F at this
    simp_rw [mul_assoc, ← Finset.mul_sum] at this
    exact (mul_eq_zero.mp this).resolve_left dne
  have := congrArg qbar.val.toRingHom h
  simp only [map_sum, map_mul, map_entry, map_intCast, map_zero] at this
  exact this

end Param

/-! ## Combination -/

def ArcEstimates : Prop :=
  ∀ᶠ p : Param in large, ∃ G, p.ArcConditions G

structure AuxEstimates : Prop where
  count (da dk : ℕ) (ha : 0 < da) (hk : 0 < dk) (A : ℝ) (hA : 1 ≤ A) :
    ∀ᶠ p : Param in large, p.CountCondition da dk A (Real.exp ((dk+1 : ℝ) * p.budget))
  transfer (c : ℝ) (hc : 0 < c) (V : ℕ → ℝ) (hv : ∀ z, 1 ≤ V z) (a : ℂ) :
    ∀ᶠ p : Param in large, ∃ A, ‖a‖ * (p.D+1 : ℝ) ≤ A ∧ p.TransferConditions c (V p.1) A

theorem Auxiliary.assemblyStep (height : HeightInput) (est : AuxEstimates) : Auxiliary := by
  apply auxiliary_of_source est.transfer height.nonneg
  intro a d
  obtain ⟨da, hda, A, ha⟩ := height.fixed a
  filter_upwards [est.count da (d+1) hda (Nat.succ_pos _) A ha.one_le] with p hc
  intro κ hd hb
  exact p.source_exists ha (height.bound κ (d+1) (hd.trans (Nat.le_succ _)) _ hb) hc

open scoped Real

theorem TateSeparation.assemblyStep (rank : Rank) (est : ArcEstimates) (aux : Auxiliary) :
    TateSeparation := by
  intro a
  have hne : 1/(2*π*Complex.I) ≠ 0 :=
    one_div_ne_zero (by simp [Real.pi_ne_zero])
  rw [mul_comm, ← div_inv_eq_mul, ← one_div]
  exact aux _ hne (obstruction_tate rank est) a

end OAI.NumberTheory.Transcendence.Exponential.ME
