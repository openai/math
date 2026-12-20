module

public import OAI.NumberTheory.RankCircuits.Sharp.Payload.Tiles

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload

open Real Module NumberField Filter Function

variable {K : Type} [Field K]


namespace Stage

variable [NumberField K] (s : Stage K)

def n := ⌈200 * s.R⌉₊

lemma nhi : (s.n : ℝ) ≤ 201 * s.R :=
  (Nat.ceil_lt_add_one (show 0 ≤ 200 * s.R by linarith [s.R0])).le.trans
    (by linarith [s.highR])

def tail : Strip (.wide (K := K)) s.n s.fine :=
  (Strip.peel _ _ (fun _ => 0)).choose

lemma tail_exact (y : s.alphabet) : s.tail.error y.val = 0 := by
  have hwidth : exp (s.fine - s.n) < 1 := by
    apply exp_lt_one_iff.mpr
    have : 200 * s.R ≤ s.n := Nat.le_ceil _
    linarith [s.narrow, s.fine_small, s.R0]
  have hy : Zoom.Bound .wide s.fine (y.val : K) := by
    refine ⟨⟨y.val, rfl⟩, fun σ _ => ?_⟩
    apply (norm_le_har (s.little y σ) (s.little y _)).trans
    linarith [s.room, s.err_nonneg, exp_pos s.fine]
  have he : Zoom.Bound .wide (s.fine - s.n) (s.tail.error y.val) :=
    ((Strip.peel _ _ (fun _ => 0)).choose_spec _ hy).1
  obtain ⟨z,e⟩ := he.integral
  rw [e] at he ⊢
  exact tiny_zero z (fun σ => (he.norm σ trivial).trans_lt hwidth)

/-- One token per sign of each tile step; one per chip of each net layer. -/
abbrev Key := (Arch K × Fin s.J × Bool) ⊕ (Fin s.n × Chip (.wide (K := K)))

lemma key_count : (Fintype.card s.Key : ℝ) ≤ s.tokens := by
  have hh := s.H0
  have hr := s.R0
  simp [Key, arch_count]
  calc
    _ ≤ s.H * (21 * s.R * 2) + 201 * s.R * s.H := by
      gcongr
      · exact s.highD
      · exact s.Jhi
      · exact s.nhi
      · exact s.highN
    _ ≤ s.tokens := by unfold tokens; nlinarith [mul_pos hh hr]

def coeff : s.Key → K
  | .inl (τ, i, b) => s.stone τ i b
  | .inr (i, j) => s.tail.c i j

def bit (a : s.Map) (y : s.alphabet) : s.Key → ℤ
  | .inl (τ, i, b) => if b = a τ i then 1 else 0
  | .inr (i, j) => s.tail.bit i j y.val

lemma bits (a y t) : s.bit a y t = 0 ∨ s.bit a y t = 1 := by
  rcases t with ⟨τ, i, b⟩ | ⟨i,j⟩
  · rw [bit]; split <;> simp
  · exact s.tail.bits ..

lemma coeff_half (t) : Half (s.coeff t) := by
  rcases t with ⟨τ, i, b⟩ | ⟨i,j⟩
  · exact Half.integral _
  · obtain ⟨x,h⟩ := (s.tail.size i j).integral
    rw [coeff, h]
    exact Half.integral _

lemma repr (a y) : ∑ t, s.coeff t * s.bit a y t = s.boost a y := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, coeff, bit,
    s.tail.repr (s.tail_exact y)]
  simp [boost]

open scoped Classical in
/-- Price by token and row. Own tile bits have fare increasing with
insignificance; everything else has top fare. -/
def fare (v : Row K) : s.Key → ℝ
  | .inl (τ, i, _) => if row τ = v then i.val / (32*s.M) else s.P
  | .inr _ => s.P

lemma fare_nonneg (v t) : 0 ≤ s.fare v t := by
  have hp := s.P0
  have hm : 0 < s.M := by linarith [s.hM]
  rcases t with ⟨τ, i, b⟩ | ⟨i,j⟩
  · rw [fare]
    split <;> positivity
  · exact hp.le

lemma fare_le (v t) : s.fare v t ≤ s.P := by
  rcases t with ⟨τ, i, b⟩ | ⟨i,j⟩
  · rw [fare]
    split
    · rw [div_le_iff₀ (by linarith [s.hM])]
      calc
        _ ≤ (s.J : ℝ) := by exact_mod_cast i.isLt.le
        _ ≤ 32*s.R := by linarith [s.Jhi, s.R0]
        _ = _ := by unfold R; ring
    · exact le_rfl
  · exact le_rfl

lemma posted (v t) (ht : s.fare v t ≤ 100*s.g)
    (a a' : s.Map) (y y') (ha : ∀ σ, row σ = v → a σ = a' σ) :
    s.bit a y t = s.bit a' y' t := by
  have h : 100*s.g < s.P := by linarith [s.gP, s.g0]
  rcases t with ⟨τ, i, b⟩ | ⟨i,j⟩
  · rw [fare] at ht
    split at ht
    · rename_i e
      rw [bit, bit, ha _ e]
    · exact (h.not_ge ht).elim
  · exact (h.not_ge ht).elim

/-- Token coefficients are small as billed, in each real coordinate. -/
lemma coeff_small (σ : Arch K) (t) :
    ‖σ (s.coeff t)‖ ≤ exp (s.W - 4*s.M * s.fare (row σ) t) := by
  let q := s.W - 4*s.M * s.fare (row σ) t
  have hm : 0 < s.M := by linarith [s.hM]
  have hq : s.fine ≤ q := by
    have h := mul_le_mul_of_nonneg_left (s.fare_le (row σ) t)
      (show 0 ≤ 4*s.M by positivity)
    rw [mul_assoc 4 s.M s.P] at h
    change _ ≤ 4*s.R at h
    unfold q
    linarith [s.fine_small, s.R0]
  change _ ≤ exp q
  rcases t with ⟨τ, i, b⟩ | ⟨i,j⟩
  · have hr : HR.rad K ≤ exp q / 2 := by
      linarith [s.highRad, s.HR_le, s.fine_big, s.R0, add_one_le_exp q]
    rw [coeff]
    suffices hh : ∀ γ, row γ = row σ → |har γ (s.stone τ i b)| ≤ exp q from
      norm_le_har (hh _ rfl) (hh _ (row_star _))
    intro γ hg
    have ht : |s.target τ i b γ| ≤ exp q / 4 := by
      rw [target]
      split
      · subst γ
        unfold q
        rw [fare, ite_eq_left hg, step_abs, jump]
        apply div_le_div_of_nonneg_right _ (by norm_num)
        rw [exp_le_exp, sub_le_sub_iff_left]
        calc
          _ = i.val * (1/8:ℝ) := by field_simp; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [ln2_dn]) (Nat.cast_nonneg _)
      · rw [abs_zero]; positivity
    rw [← sub_add_cancel (har γ (s.stone τ i b)) (s.target τ i b γ)]
    apply (abs_add_le ..).trans
    have step : |har γ (s.stone τ i b) - s.target τ i b γ| ≤ exp q / 2 :=
      (HR.approx_close ..).trans hr
    linarith [exp_pos q]
  · rw [coeff]
    apply ((s.tail.size i j).norm σ trivial).trans
    rw [exp_le_exp]
    exact (sub_le_self _ (Nat.cast_nonneg _)).trans hq

lemma fares [IsTotallyComplex K] (v : Row K) :
    ∑ t, exp (-(s.fare v t)) ≤ s.L * exp s.g := by
  classical
  let bonus : s.Key → ℝ
    | .inl (τ,i,_) => if row τ = v then exp (0 - i.val / (32*s.M)) else 0
    | .inr _ => 0
  have bound t : exp (-(s.fare v t)) ≤ exp (-s.P) + bonus t := by
    rcases t with ⟨τ, i, b⟩ | ⟨i,j⟩
    · by_cases e : row τ = v <;> simp [bonus, fare, e, (exp_pos _).le]
    · simp [bonus, fare]
  have bs : ∑ t, bonus t ≤ 4 * (1 + 32*s.M) := by
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, bonus, Finset.sum_const,
      Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, mul_zero]
    rw [add_zero, Finset.sum_comm]
    simp only [← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, row_filter,
      nsmul_eq_mul]
    have h := geometric s.J 0 (show 0 < 32*s.M by linarith [s.hM])
    rw [exp_zero] at h
    push_cast
    linarith
  apply (Finset.sum_le_sum (fun t _ => bound t)).trans
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have tv : Fintype.card s.Key * exp (-s.P) ≤ (s.L : ℝ) := by
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
    exact s.key_count.trans s.tokens_bound
  apply (add_le_add tv bs).trans
  calc
    _ ≤ s.L * (5+128*s.A) := by unfold M; linarith [s.hL]
    _ ≤ _ := by
      gcongr
      linarith [s.hg, s.largeC, s.hA, add_one_le_exp s.g]

end Stage

end OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
