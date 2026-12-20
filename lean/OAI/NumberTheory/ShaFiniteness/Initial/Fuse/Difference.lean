module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Order.Archimedean

/-! Density from differences and prime-log periods. -/

public section
namespace OAI.NumberTheory.ShaFiniteness

private theorem cyclic_power {r x : ℝ} (hx : 0 < x)
    (hm : x ∈ AddSubgroup.closure ({r} : Set ℝ)) :
    ∃ n : ℕ, 0 < n ∧ x = n * |r| := by
  rw [← AddSubgroup.zmultiples_eq_closure] at hm
  obtain ⟨k, rfl⟩ := hm
  change 0 < k • r at hx
  have e : k • r = k.natAbs * |r| := by
    rw [← abs_of_pos hx, zsmul_eq_mul, abs_mul]
    simp
  refine ⟨k.natAbs, ?_, e⟩
  exact_mod_cast pos_of_mul_pos_left (e ▸ hx) (abs_nonneg _)

private theorem two_logs {p q : Nat.Primes} (hne : p.val < q.val)
    (H : AddSubgroup ℝ) (hp : Real.log p.val ∈ H) (hq : Real.log q.val ∈ H) :
    Dense (H : Set ℝ) := by
  rcases H.dense_or_cyclic with h|⟨r, rfl⟩
  · exact h
  have hp1 : (1:ℝ) < p.val := by exact_mod_cast p.prop.one_lt
  have hq1 : (1:ℝ) < q.val := by exact_mod_cast q.prop.one_lt
  obtain ⟨m, hm, em⟩ := cyclic_power (Real.log_pos hp1) hp
  obtain ⟨n, -, en⟩ := cyclic_power (Real.log_pos hq1) hq

  have e : (p.val:ℝ)^n = (q.val:ℝ)^m := by
    apply Real.log_injOn_pos (pow_pos (zero_lt_one.trans hp1) _) (pow_pos (zero_lt_one.trans hq1) _)
    rw [Real.log_pow, Real.log_pow, em, en]
    ring
  have E : p.val^n = q.val^m := by exact_mod_cast e
  have h : q.val ∣ p.val^n := E.symm ▸ dvd_pow_self _ hm.ne'
  exact (hne.not_ge (Nat.le_of_dvd p.prop.pos (q.prop.dvd_of_dvd_pow h))).elim

theorem dense_differences (P : ℝ → Prop) (nn : ∀ {x}, P x → 0 ≤ x)
    (sub : ∀ {x y}, P x → P y → y ≤ x → P (x-y))
    (logs : ∀ n : ℕ, ∃ p : Nat.Primes, n < p.val ∧ P (Real.log p.val))
    {x : ℝ} (hx : 0 ≤ x) :
    x ∈ closure {z | x ≤ z ∧ P z} := by
  obtain ⟨p, -, hp⟩ := logs 0
  obtain ⟨q, hne, hq⟩ := logs p.val
  have zero : P 0 := by simpa using sub hp hp le_rfl
  have add {y z} (hy : P y) (hz : P z) : P (y+z) := by
    obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp (y+z))
    obtain ⟨r, hg, hr⟩ := logs n
    have h : y+z < Real.log r.val := Real.lt_log_iff_exp_lt (by exact_mod_cast r.prop.pos) |>.mpr
      (hn.trans (by exact_mod_cast hg))
    have k := sub (sub hr hy (by linarith [nn hz])) hz (by linarith)
    have e := sub hr k (by linarith [nn hy, nn hz])
    rwa [sub_sub, sub_sub_cancel] at e
  let H : AddSubgroup ℝ :=
    { carrier := {z | ∃ a b, P a ∧ P b ∧ z = a - b}
      zero_mem' := ⟨0, 0, zero, zero, (sub_self _).symm⟩
      neg_mem' := by
        rintro _ ⟨a, b, ha, hb, rfl⟩
        exact ⟨b, a, hb, ha, neg_sub ..⟩
      add_mem' := by
        rintro _ _ ⟨a, b, ha, hb, rfl⟩ ⟨c, d, hc, hd, rfl⟩
        exact ⟨a+c, b+d, add ha hc, add hb hd, by ring⟩ }
  have dense := two_logs hne H ⟨_, _, hp, zero, (sub_zero _).symm⟩ ⟨_, _, hq, zero, (sub_zero _).symm⟩
  refine Metric.mem_closure_iff.mpr (fun ε hε => ?_)
  obtain ⟨z, hz, h₁, h₂⟩ := dense.exists_between (show x < x+ε by linarith)
  refine ⟨z, ⟨h₁.le, ?_⟩, by rw [Real.dist_eq, abs_lt]; constructor <;> linarith⟩
  obtain ⟨a, b, ha, hb, rfl⟩ := hz
  exact sub ha hb (by linarith)

end OAI.NumberTheory.ShaFiniteness
