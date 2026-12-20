module
public import OAI.NumberTheory.ShaAV.MX.RI.Template

/-!
# Scaling up from the template

Write `H = R*e`. Besides the slack `q` already in the degree
`R+q`, allow `H` slack at the large scale. Then arbitrary jets can
be lifted if

  (R+q) * m ≤ H * (n-H),

with `m` the weight cutoff and `n` the degree.

To lift the monomial of index `d`:
* If its axial exponent is small (< H), the slack pays for
  representing the monomial directly.
* Otherwise, peel off `H` from that exponent, use the template, and
  recurse for the residual exponents at smaller scale. Correct the
  tail terms from the template by recursion at larger weights.

Use potential `n + m - weight d`. Each unit consumed gives budget
`stepCost`. This pays for peeling; a tail term with weight gain `Δ`
can use `Δ` times the budget. This is enough for coefficient
growth *and* a degree-dependent summation penalty (`charge`).
-/

namespace SAV.MX.RI.Alphabet

noncomputable section

open MvPowerSeries Finsupp Taylor

variable {R e q n m : ℕ}

@[expose] public def Fits (R e q n m : ℕ) : Prop :=
  (R+q) * m + (R*e)^2 ≤ (R*e) * n

variable [NeZero e]

private lemma fits_peel (hr : 0 < R) (h : Fits R e q n (m + R*e)) :
    ∃ n', n = n' + (R+q) ∧ Fits R e q n' m := by
  unfold Fits at *
  rw [mul_add, add_right_comm, mul_comm (R+q) (R*e)] at h
  have hlo : R+q ≤ n :=
    Nat.le_of_mul_le_mul_left (show R*e*(R+q) ≤ R*e*n by omega) (mul_pos hr (NeZero.pos e))
  obtain ⟨n',hn'⟩ := Nat.exists_eq_add_of_le hlo
  rw [hn', add_comm _ n', mul_add (R*e) n'] at h
  exact ⟨n', by omega, Nat.le_of_add_le_add_right h⟩

variable {σ : Type} {z : σ}

private lemma fits_small (hr : 0 < R) (h : Fits R e q n m)
    {d : σ →₀ ℕ} (hd : weight (weights z e) d ≤ m) (hs : d z < R*e) :
    d.degree ≤ n := by
  apply Nat.le_of_mul_le_mul_left (c := R*e) _ (mul_pos hr (NeZero.pos e))
  rw [degree_decomp z d, mul_add]
  rw [wt_decomp] at hd
  refine le_trans (Nat.add_le_add ?_ ?_) h
  · rw [mul_assoc, mul_comm e]
    exact Nat.mul_le_mul (Nat.le_add_right ..) ((Nat.le_add_right ..).trans hd)
  · rw [sq]
    exact Nat.mul_le_mul_left _ hs.le

@[expose] public def stepCost (σ : Type) [Fintype σ] (C L q e R : ℝ) : ℝ :=
  charge σ C (R+q) (setupCost σ C L q e R) (R*e + 1)

variable {ι : Type} [Fintype ι] [Fintype σ]
    {A : Alphabet ι σ} {C L : ℝ}

omit [NeZero e] in
public lemma Axis.stepCost_nonneg (h : A.Axis z e q C L) (R : ℕ) :
    0 ≤ stepCost σ C L q e R :=
  charge_nonneg h.nonneg (by positivity) (h.setupCost_nonneg R) (by positivity)

omit [NeZero e] in
private lemma base_le (h : A.Axis z e q C L) (R : ℕ) :
    C ≤ stepCost σ C L q e R := by
  have hC := h.nonneg
  have h0 : C ≤ C * (R+q+(R*e + 1 : ℝ)) := by
    apply le_mul_of_one_le_right hC
    rw [← add_assoc, add_comm _ 1]
    exact le_add_of_nonneg_right (by positivity)
  unfold stepCost charge
  apply le_trans h0
  linarith only [h.setupCost_nonneg R, show 0 ≤ R*(e : ℝ) + 1 + Fintype.card σ by positivity]

private lemma tail_cost (h : A.Axis z e q C L)
    {d : σ →₀ ℕ} {k : ℕ} (hk : 0 < k)
    (hd : weight (weights z e) d = R*e + k) :
    charge σ C (R+q) (setupCost σ C L q e R) d.degree ≤ stepCost σ C L q e R * k := by
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  apply charge_scale hk' h.nonneg
  · exact le_mul_of_one_le_right (by positivity) hk'
  · exact le_mul_of_one_le_right (h.setupCost_nonneg R) hk'
  · have h1 := degree_le_weight (weights_pos z (NeZero.pos e)) d
    rw [hd] at h1
    exact_mod_cast h1.trans (show R*e+k ≤ (R*e+1)*k by
      rw [add_mul, one_mul]
      apply Nat.add_le_add_right
      exact Nat.le_mul_of_pos_right _ hk)

private lemma tile_aux (h : A.Axis z e q C L) (hr : 0 < R)
    (b : ℕ) (hfit : Fits R e q n m)
    {d : σ →₀ ℕ} (hd : weight (weights z e) d ≤ m)
    (hfuel : n + m ≤ b + weight (weights z e) d) :
    A.Jet n (stepCost σ C L q e R * b) (weights z e) m (monomial d 1) := by
  classical
  induction b using Nat.strong_induction_on generalizing n m d with
  | h b ih =>
    rcases lt_or_ge (d z) (R*e) with hs | hs
    · have hp := h.toBasis.monomial (fits_small hr hfit hd hs)
      exact (hp.jet _ _).mono (mul_le_mul (base_le h R)
        (by exact_mod_cast (show n ≤ b by omega)) (by positivity) (h.stepCost_nonneg R))
    -- Peel the distinguished power and lift the template product.
    obtain ⟨μ,hμ⟩ := exists_add_of_le (single_le_iff.mpr hs)
    rw [add_comm] at hμ
    rw [hμ, map_add, wt_axis] at hd hfuel
    obtain ⟨g,hg,hgi⟩ := h.template R
    rw [Taylor.cut_eq_cut_iff] at hgi
    simp only [coeff_monomial] at hgi
    rw [hμ]
    apply h.toGrowth.repair hg μ _ (by rw [hgi _ (wt_axis _ _ _).le, if_pos rfl])
    · obtain ⟨m',hm⟩ : ∃ m', m = m' + R*e := ⟨m - R*e, by omega⟩
      subst m
      obtain ⟨n',hn,hfit'⟩ := fits_peel hr hfit
      subst n
      have hp := ih (b-1) (by omega) hfit' (d := μ) (by omega) (by omega)
      have hz (u : σ →₀ ℕ) (hu : weight (weights z e) u < R*e) : coeff u g = 0 := by
        rw [hgi _ hu.le, if_neg]
        rintro rfl
        rw [wt_axis] at hu
        omega
      refine (hp.mul hg hz).mono ?_
      have hl : setupCost σ C L q e R ≤ stepCost σ C L q e R - 1 :=
        charge_lower h.nonneg (by positivity) (by positivity)
      rw [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
      linarith only [hl]
    -- Correct higher-weight errors.
    · intro u hu hne hgu
      have hgain : R*e < weight (weights z e) u := by
        by_contra! hbad
        exact hgu ((hgi u hbad).trans (if_neg hne))
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hgain.le
      have hwt := map_add (weight (weights z e)) μ u
      have hp := ih (b-k) (by omega) hfit hu (by omega)
      refine hp.mono ?_
      rw [Nat.cast_sub (by omega : k ≤ b), Nat.cast_add]
      linarith only [tail_cost h (by omega) hk]

public lemma Axis.tile (h : A.Axis z e q C L) (hr : 0 < R) (hfit : Fits R e q n m)
    {d : σ →₀ ℕ} (hd : weight (weights z e) d ≤ m) :
    A.Jet n (stepCost σ C L q e R * (n + m : ℝ)) (weights z e) m (monomial d 1) := by
  rw [← Nat.cast_add]
  exact tile_aux h hr _ hfit hd (Nat.le_add_right ..)

end

end SAV.MX.RI.Alphabet
