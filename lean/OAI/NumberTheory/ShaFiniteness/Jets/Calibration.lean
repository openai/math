module
public import OAI.NumberTheory.ShaFiniteness.Jets.Fixture
public import OAI.NumberTheory.ShaFiniteness.Jets.Localization
public import OAI.NumberTheory.ShaFiniteness.Green.Clear

/-!
## Uniform clearing and archimedean calibration of tests
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter Jet Classical

/-- A common formal disk scale. -/
structure Caliber (E : Geo) (u : Param) where
  a : ℕ
  a_pos : 0 < a
  fin (p : Nat.Primes) (e : ℂ ≃+* Cp p) : (World.fin e).v a * E.slack (.fin e) ≤ 1
  slack (e : AutC) : E.slack (.inf e) ^ 1000 ≤ u.L
  m : ℕ
  m_def : m = (a*u.D) ^ 650
  m_bound : (m:ℝ) ≤ mMax u

namespace Caliber

lemma available (E : Geo) : ∀ᶠ u in large, Nonempty (Caliber E u) := by
  obtain ⟨a,ha,hf⟩ := clear_slack E
  filter_upwards [Param.tendsto_L.eventually
    (eventually_ge_atTop (max 2 (E.Cgeo:ℝ) ^ 1000)),
    Param.tendsto_L.eventually (eventually_ge_atTop (a:ℝ))] with u hu hu'
  exact ⟨a,ha,hf,fun e => by simpa using hu,_,rfl,by money only [hu']⟩

variable {E : Geo} {u : Param} (c : Caliber E u)

lemma m_pos : 0 < c.m := by
  have h (k m : ℕ) (hm : m = (c.a*u.D)^k) : 0 < m :=
    hm.symm ▸ pow_pos (mul_pos c.a_pos u.D_pos) k
  exact h 650 c.m c.m_def

instance : NeZero c.m := ⟨c.m_pos.ne'⟩

variable {K : Amb} [NumberField K] [IsGalois ℚ K]
  (A : Arena E u K) {d j k : ℕ} {P : Pt}

private lemma arch15 (e : AutC) (hp : addOrderOf (u.D • P) = 15) :
    1 ≤ 15 * u.D * E.rho (.inf e) P := by
  have hg : P ∈ grid (15*u.D) := by
    rw [mem_grid, mul_smul, ← hp, addOrderOf_nsmul_eq_zero]
  have ne : P ≠ 0 := by rintro rfl; simp at hp
  simpa using E.rho_grid (.inf e) (Nat.mul_pos (by decide) u.D_pos) hg ne

private lemma fin15 {p : Nat.Primes} (e : ℂ ≃+* Cp p) (hp : addOrderOf (u.D • P) = 15) :
    E.rho (.fin e) P = 1 := by
  mist only [rho_fifteen E e hp]

variable [NeZero d]

private lemma alpha15 (hd : d ∣ u.D) (hj : Dyad j) :
    addOrderOf (u.D • ((reference A hd).packet hj).α) = 15 :=
  (Dyad.D u).fifteen ((hj.mul ((Dyad.D u).of_dvd hd)).fifteen A.b15_order)

private lemma site15 (hd : d ∣ u.D) (hj : Dyad j) (hp : P ∈ grid u.D) :
    addOrderOf (u.D • (((reference A hd).packet hj).b + d • P)) = 15 := by
  rw [smul_add, smul_comm u.D d, mem_grid.mp hp, smul_zero, add_zero]
  exact (Dyad.D u).fifteen A.b15_order

include c in
lemma arch_budget (hd : d ∣ u.D) (hj : Dyad j) (hp : P ∈ grid u.D) (e : AutC) :
    ((reference A hd).packet hj).Budget (.inf e) P (15 * u.D) := by
  have h1 : (1:ℝ) ≤ d := by exact_mod_cast NeZero.pos d
  refine ⟨by money only [c.slack e], ?_, ?_, ?_, ?_⟩
  · rw [World.loss_inf]
    money only [Nat.le_of_dvd u.D_pos hd]
  · rw [World.inf_nat]
    money only [h1]
  · rw [mul_comm]; exact arch15 e (alpha15 A hd hj)
  · rw [mul_comm]; exact arch15 e (site15 A hd hj hp)

lemma finite_budget (hd : d ∣ u.D) (hj : Dyad j) (hp : P ∈ grid u.D)
    {p : Nat.Primes} (e : ℂ ≃+* Cp p) :
    ∃ M, ((reference A hd).packet hj).Budget (.fin e) P M ∧
      M ^ 650 * (World.fin e).v c.m ≤ 1 := by
  let w := World.fin e
  have ha := w.v_nat_both c.a c.a_pos.ne'
  have hD := w.v_nat_both u.D u.D_pos.ne'
  have hs : E.slack (.fin e) ≤ ((World.fin e).v c.a * (World.fin e).v u.D)⁻¹ := by
    mist only [ha,hD,c.fin p e]
  refine ⟨_,⟨hs, by mist only [hs], ?_, ?_, ?_⟩, ?_⟩
  · have hx : (World.fin e).v u.D ≤ (World.fin e).v d := by
      obtain ⟨x,hx⟩ := hd
      rw [hx]; push_cast
      mist only
    mist only [ha,hD,hx]
  · rw [fin15 e (alpha15 A hd hj)]
    mist only [hs]
  · rw [fin15 e (site15 A hd hj hp)]
    mist only [hs]
  · rw [c.m_def, Nat.cast_pow, Nat.cast_mul, map_pow, map_mul, ← mul_pow]
    exact pow_le_one₀ (by mist only) (by mist only)

end Caliber

variable {E : Geo} {u : Param} {d j k : ℕ} [NeZero d] {P : Pt}

namespace Packet

lemma test_entry {H : Packet E d j} {w : World} {M : ℝ} (h : H.Budget w P M)
    (m : ℕ) [NeZero m] (x y : Leaf d j k) :
    w.v (H.test P m k x y) ≤
      (M ^ 650 * w.v m) ^ (j + (y.2.val - x.2.val)) := by
  rw [test, Matrix.smul_apply, flat_coeff, smul_eq_mul, map_mul, map_pow]
  have m0 := one_pos.trans_le h.one
  have hn : 0 ≤ M ^ 650 * w.v m := mul_nonneg (by positivity) (w.v.nonneg _)
  split
  · apply (mul_le_mul_of_nonneg_left (h.scaled m _ _ _) (pow_nonneg (w.v.nonneg _) _)).trans
    rw [← mul_assoc, ← mul_pow, pow_add, Jet.diff_val, mul_comm (w.v m)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg (by positivity) (w.v.nonneg _)) (by mist only [h.one]) _)
      (pow_nonneg hn _)
  · rw [map_zero,mul_zero]
    exact pow_nonneg hn _

lemma test_tri (H : Packet E d j) (P) (m : ℕ) [NeZero m] (x y : Leaf d j k)
    (hne : y.2 < x.2) : H.test P m k x y = 0 := by
  rw [test, Matrix.smul_apply, flat_coeff, ite_eq_right (not_le_of_gt hne), smul_zero]

end Packet

namespace Caliber

variable (c : Caliber E u) {K : Amb} [NumberField K] [IsGalois ℚ K]
  (A : Arena E u K)

lemma arch_bound (hd : d ∣ u.D) (hj : Dyad j) (hp : P ∈ grid u.D)
    (e : AutC) (x y : Leaf d j k) :
    ‖e (((reference A hd).packet hj).test P c.m k x y)‖ ≤
      sharp u (j + (y.2.val:ℝ) - x.2.val) := by
  rcases lt_or_ge y.2 x.2 with h|h
  · rw [Packet.test_tri _ _ _ _ _ h, map_zero, norm_zero]
    exact (Real.exp_pos _).le
  apply (Packet.test_entry (c.arch_budget A hd hj hp e) c.m x y).trans
  rw [World.inf_nat]
  have hb : (15 * (u.D:ℝ)) ^ 650 * (c.m:ℝ) ≤ sharp u 1 := by money only [c.m_bound]
  apply (pow_le_pow_left₀ (by positivity) hb _).trans
  rw [sharp, sharp, ← Real.exp_nat_mul, Nat.cast_add, Nat.cast_sub (Fin.le_def.mp h)]
  exact le_of_eq (by congr 1; ring)

lemma arch_coarse (hd : d ∣ u.D) (hj : Dyad j) (hp : P ∈ grid u.D)
    (e : AutC) (x y : Leaf d j k) :
    ‖e (((reference A hd).packet hj).test P c.m k x y)‖ ≤ sharp u (j+k) :=
  (c.arch_bound A hd hj hp e x y).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by money only [y.2.isLt]) u.L_pos.le))

lemma fin_bound (hd : d ∣ u.D) (hj : Dyad j) (hp : P ∈ grid u.D)
    {p : Nat.Primes} (e : ℂ ≃+* Cp p) (x y : Leaf d j k) :
    ‖e (((reference A hd).packet hj).test P c.m k x y)‖ ≤ 1 := by
  obtain ⟨M,h,hM⟩ := c.finite_budget A hd hj hp e
  exact (Packet.test_entry h c.m x y).trans (pow_le_one₀ (by mist only [h.one]) hM)

end Caliber
end OAI.NumberTheory.ShaFiniteness.Jets
