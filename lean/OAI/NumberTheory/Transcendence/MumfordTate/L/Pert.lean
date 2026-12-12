module

public import OAI.NumberTheory.Transcendence.MumfordTate.L.TapeBounds
public import OAI.NumberTheory.Transcendence.MumfordTate.L.TapeRank
public import OAI.NumberTheory.Transcendence.MumfordTate.L.MatSeries
public import OAI.NumberTheory.Transcendence.MatrixApprox.Tensor
public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.RootGrid

/-!
# Perturbations with a paid error

Operator-norm variant of `MatrixApprox.Near`, for dimension-independent bounds.
We provide calculus rules, in particular for squares and chains of squares
commuting up to these perturbations. We also include an analytic estimate:
recovering convolutions with Taylor series at low rank, by sampling.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.L
open MatrixApprox
open Matrix
open scoped Kronecker Matrix.Norms.Operator

variable {K I J S T U V : Type}
  [NormedField K] [Fintype I] [Fintype J] [Fintype S] [Fintype T]
  [Fintype U] [Fintype V] {a b r s e e' : ℝ}

/-- `A` differs from `B` by paid error plus low rank. -/
def Pert (r e : ℝ) (A B : Matrix I J K) : Prop :=
  ∃ A', LowRank r (A - A') ∧ Paid e (A' - B)

namespace Pert

variable {A B C : Matrix I J K}

theorem near (h : Pert r e A B) : Near r e A B := by
  obtain ⟨A',hl,hp⟩ := h
  exact ⟨_, hl, by simpa using hp.small⟩

theorem mono (h : Pert r e A B) (hrs : r ≤ s) (he : e ≤ e') : Pert s e' A B := by
  obtain ⟨_,hl,hp⟩ := h
  exact ⟨_,hl.mono hrs,hp.mono he⟩

theorem iff_diff : Pert r e A B ↔
    ∃ D, LowRank r D ∧ Paid e (A - B - D) := by
  constructor
  · rintro ⟨A',hl,hp⟩
    exact ⟨_,hl,by simpa using hp⟩
  · rintro ⟨D,hl,hp⟩
    exact ⟨A-D, by simpa, by rwa [sub_right_comm]⟩

theorem sub_congr {D : Matrix I J K} (h : Pert r e A B) (heq : C - D = A - B) :
    Pert r e C D := by
  rwa [iff_diff, heq, ← iff_diff]

theorem symm (h : Pert r e A B) : Pert r e B A := by
  obtain ⟨D,hl,hp⟩ := iff_diff.mp h
  exact iff_diff.mpr ⟨_,hl.neg,by
    rw [show B - A - -D = -(A-B-D) by abel]; exact hp.neg⟩

theorem low (hl : LowRank r (A - B)) : Pert r e A B :=
  ⟨B, hl, by rw [sub_self]; exact Paid.zero⟩

theorem pay (hp : Paid e (A - B)) : Pert 0 e A B :=
  ⟨A, by rw [sub_self]; exact LowRank.zero, hp⟩

theorem refl : Pert 0 e A A := pay (by rw [sub_self]; exact Paid.zero)

theorem low_trans (hl : LowRank r (A - B)) (h : Pert s e B C) : Pert (r+s) e A C := by
  obtain ⟨_,hk,hp⟩ := h
  exact ⟨_,hl.sub_trans hk,hp⟩

theorem trans_low (h : Pert r e A B) (hl : LowRank s (B - C)) : Pert (r+s) e A C := by
  rw [add_comm]
  exact (low_trans hl.sub_symm h.symm).symm

theorem trans_pay (h : Pert r e A B) (hp : Paid e (B - C)) : Pert r (e + fee K) A C := by
  obtain ⟨_,hl,hk⟩ := h
  exact ⟨_,hl,by simpa only [sub_add_sub_cancel] using hk.add hp⟩

theorem trans (h : Pert r e A B) (k : Pert s e B C) :
    Pert (r+s) (e + fee K) A C := by
  obtain ⟨_,hl,hp⟩ := k
  exact (h.trans_low hl).trans_pay hp

theorem left (h : Pert r e A B) {D : Matrix S I K} (hp : Paid a D) :
    Pert r (a+e) (D * A) (D * B) := by
  obtain ⟨_,hl,hk⟩ := h
  exact ⟨_,hl.sub_left D,by rw [← Matrix.mul_sub]; exact hp.mul hk⟩

theorem right (h : Pert r e A B) {D : Matrix J S K} (hp : Paid a D) :
    Pert r (e+a) (A * D) (B * D) := by
  obtain ⟨_,hl,hk⟩ := h
  exact ⟨_,hl.sub_right D,by rw [← Matrix.sub_mul]; exact hk.mul hp⟩

theorem submatrix (h : Pert r e A B) (u : S → I) {v : T → J} (hv : Function.Injective v) :
    Pert r e (A.submatrix u v) (B.submatrix u v) := by
  obtain ⟨A',hl,hp⟩ := h
  exact ⟨A'.submatrix u v, hl.submatrix u v, hp.submatrix u hv⟩

theorem layout {A B : Matrix (I × J × S) (T × U × V) K} (h : Pert r e A B) :
    Pert r e (layout A) (layout B) := h.submatrix _ (Equiv.prodAssoc ..).injective

theorem kron_left (h : Pert r e A B) {D : Matrix S T K} (hl : LowRank s D) (hp : Paid a D) :
    Pert (s*r) (a+e) (D ⊗ₖ A) (D ⊗ₖ B) := by
  obtain ⟨A',hk,hq⟩ := h
  refine ⟨D ⊗ₖ A', ?_, ?_⟩
  · rw [← kronecker_sub]; exact hl.kronecker hk
  · rw [← kronecker_sub]; exact hp.kron hq

theorem kron_right (h : Pert r e A B) {D : Matrix S T K} (hl : LowRank s D) (hp : Paid a D) :
    Pert (r*s) (e+a) (A ⊗ₖ D) (B ⊗ₖ D) := by
  obtain ⟨A',hk,hq⟩ := h
  refine ⟨A' ⊗ₖ D, ?_, ?_⟩
  · rw [← sub_kronecker]; exact hk.kronecker hl
  · rw [← sub_kronecker]; exact hq.kron hp

/-- Multiplying perturbations when just the primed factors have size estimates.
`p` tracks precision relative to the size. -/
theorem mul {p : ℝ} (hp : 0 ≤ p) {A A' : Matrix I J K} {B B' : Matrix J S K}
    (h : Pert r (a-p) A A') (k : Pert s (b-p) B B')
    (ha : Paid a A') (hb : Paid b B') :
    Pert (r+s) (a + b + 2 * fee K - p) (A * B) (A' * B') := by
  obtain ⟨D,hl,hD⟩ := h
  refine low_trans (hl.sub_right B) ?_
  have hd : Paid (a + fee K) D := by
    simpa using (hD.mono (sub_le_self _ hp)).add ha
  rw [show a + b + 2 * fee K - p = (a + fee K + (b-p)) + fee K by ring]
  refine (k.left hd).trans_pay ?_
  rw [← Matrix.sub_mul]
  exact (hD.mul hb).mono (by linarith only [fee_nonneg (K := K)])

/-- Squares telescope when the composing whole arrows have size estimates. -/
theorem squares {p : ℝ}
    {A : Matrix I J K} {B : Matrix J S K}
    {A' : Matrix T U K} {B' : Matrix U V K}
    {P : Matrix I T K} {Q : Matrix J U K} {R : Matrix S V K}
    (h : Pert r (a-p) (A * Q) (P * A')) (k : Pert s (b-p) (B * R) (Q * B'))
    (ha : Paid a A) (hb : Paid b B') :
    Pert (r+s) (a+b+fee K-p) ((A * B) * R) (P * (A' * B')) := by
  rw [add_comm r, Matrix.mul_assoc, show a+b+fee K-p = a+(b-p)+fee K by ring]
  refine (k.left ha).trans ?_
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, show a+(b-p) = a-p+b by ring]
  exact h.right hb

variable {X Y : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
  [DecidableEq (X 0)] [DecidableEq (Y 0)] {n : ℕ}

theorem steps (he : e ≤ a) {A B : ∀ i, Matrix (X (i+1)) (X i) K}
    (h : ∀ i < n, Pert r e (A i) (B i))
    (hb : ∀ i < n, Paid a (B i)) :
    Pert (n * r) ((a + 2 * fee K) * n - (a-e)) (msteps A n) (msteps B n) := by
  induction n with
  | zero =>
    rw [msteps, msteps, Nat.cast_zero, zero_mul]
    exact refl
  | succ n ih =>
    have hbn := fun i (hi : i < n) => hb i (by omega)

    rw [msteps, msteps, Nat.cast_succ, add_mul, one_mul, add_comm _ r,
      show (a + 2 * fee K) * (n + 1) = a + (a + 2 * fee K) * n + 2 * fee K by ring]
    refine mul (sub_nonneg.mpr he) ?_ (ih (fun i hi => h i (by omega)) hbn)
      (hb n (by omega)) ?_
    · rw [sub_sub_cancel]
      exact h n (by omega)
    · exact (Paid.steps hbn).mono (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (mul_nonneg (by norm_num) fee_nonneg)) (by positivity))

theorem ladder {A : ∀ i, Matrix (X (i+1)) (X i) K}
    {B : ∀ i, Matrix (Y (i+1)) (Y i) K} (P : ∀ i, Matrix (X i) (Y i) K)
    (h : ∀ i < n, Pert r e (A i * P i) (P (i+1) * B i))
    (ha : ∀ i < n, Paid a (A i)) (hb : ∀ i < n, Paid a (B i)) :
    Pert (n * r) ((a + fee K) * n - (a-e))
      (msteps A n * P 0) (P n * msteps B n) := by
  induction n with
  | zero =>
    rw [msteps, msteps, Matrix.one_mul, Matrix.mul_one, Nat.cast_zero, zero_mul]
    exact refl
  | succ n ih =>
    have hbn := fun i (hi : i < n) => hb i (by omega)
    rw [msteps, msteps, Nat.cast_succ, add_mul, one_mul, add_comm _ r,
      show (a + fee K) * (n + 1) = a + (a + fee K) * n + fee K by ring]

    refine squares ?_ (ih (fun i hi => h i (by omega)) (fun i hi => ha i (by omega)) hbn)
      (ha n (by omega)) ?_
    · rw [sub_sub_cancel]
      exact h n (by omega)
    · exact (Paid.steps hbn).mono (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right fee_nonneg) (by positivity))

theorem average {A : T → Matrix I J ℂ} [Nonempty T]
    (h : ∀ t, Pert r e (A t) 0) :
    Pert (Fintype.card T * r) e ((Fintype.card T : ℂ)⁻¹ • ∑ t, A t) 0 := by
  choose A' h1 h2 using h
  refine ⟨(Fintype.card T : ℂ)⁻¹ • ∑ t, A' t, ?_, ?_⟩
  · simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Finset.sum_sub_distrib, smul_sub] using (LowRank.sum h1).smul (Fintype.card T : ℂ)⁻¹
  rw [sub_zero]
  simp only [sub_zero] at h2
  apply Paid.of_op
  rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ (by positivity)]
  simpa using norm_sum_le_of_le Finset.univ (fun t _ => (h2 t).op)

end Pert

/-! ## Sampling -/

open Real Metric

namespace Sampling

open scoped PowerSeries
open Matrix

def readout (p q : ℕ) (z : ℂ) : Matrix (Fin p) (Fin q) ℂ :=
  vecMulVec (fun i => (z^i.val)⁻¹) (fun j => z^j.val)

/-- Taylor polynomial evaluation. -/
def partialEval (l : ℕ) (z : ℂ) (A : Matrix I J ℂ⟦X⟧) :=
  ∑ k ∈ Finset.range l, z^k • A.map (PowerSeries.coeff k)

variable {p q l n : ℕ}
local notation "μ" m:max => rootsOfUnity m ℂ

open Polynomial in
private theorem orthog [NeZero n] [Fintype (μ n)] {z : ℂ} (hz : z ≠ 0)
    {i k : ℕ} (hi : i < n) (hk : k < n) :
    (∑ w : μ n, ((z * w.val : ℂ)^i)⁻¹ * (z * w.val : ℂ)^k) =
      if i = k then (Fintype.card (μ n) : ℂ) else 0 := by
  have hs := sum_roots_extract (p := (X:Polynomial ℂ)^k) (by rwa [natDegree_X_pow]) hi
  simp only [eval_pow, eval_X, Algebra.algebraMap_self, RingHom.id_apply,
    smul_eq_mul, coeff_X_pow] at hs
  simp_rw [mul_pow, mul_inv, mul_mul_mul_comm (z^i)⁻¹ _ (z^k)]
  rw [← Finset.mul_sum, hs]
  split
  · subst k; rw [inv_mul_cancel₀ (pow_ne_zero _ hz), one_mul, mul_one]
  · rw [mul_zero, mul_zero]

omit [Fintype I] [Fintype J] in
theorem conv_eq_samples [NeZero n] [Fintype (μ n)] (hl : p ≤ l) (hn : l + q ≤ n)
    {z : ℂ} (hz : z ≠ 0) (A : Matrix I J ℂ⟦X⟧) :
    conv p q A =
      (Fintype.card (μ n) : ℂ)⁻¹ • ∑ w : μ n,
        readout p q (z * w.val) ⊗ₖ partialEval l (z * w.val) A := by
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  simp only [conv, readout, of_apply, Matrix.smul_apply, Matrix.sum_apply, kroneckerMap_apply,
    vecMulVec_apply, partialEval, map_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

  have hfac (w : ℂ) (k : ℕ) (c : ℂ) :
      (w^i.1.val)⁻¹ * w^j.1.val * (w^k * c) =
      (w^i.1.val)⁻¹ * w^(j.1.val+k) * c := by rw [pow_add]; ring
  simp_rw [hfac, ← Finset.sum_mul]
  rw [Finset.sum_eq_single_of_mem (i.1.val-j.1.val) (Finset.mem_range.mpr (by omega))]
  · rw [orthog hz (by omega) (by omega)]
    split_ifs <;> first | omega | rfl | simp
  · intro k hk hne
    rw [Finset.mem_range] at hk
    rw [orthog hz (by omega) (by omega), ite_eq_right (by omega), zero_mul]

variable {f : ℂ → Matrix I J ℂ}

theorem partialEval_error (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 (2*r)))
    (hb : ∀ z ∈ sphere 0 (2*r), ‖f z‖ ≤ exp b)
    {z : ℂ} (hz : ‖z‖ = r) (l : ℕ) :
    Paid (b - l/2 + 1) (partialEval l z (matSeries 0 f) - f z) := by
  have hs := hasSum_matSeries (hf.differentiableOn.mono ball_subset_closedBall)
    (z := z) (mem_ball_zero_iff.mpr (by rw [hz]; linarith))
  simp only [sub_zero] at hs
  apply Paid.of_op
  refine le_trans (norm_sub_le_of_geometric_bound_of_hasSum (C := exp b)
    (r := 1/2) (by norm_num) ?_ hs l) ?_
  · intro i
    rw [norm_smul, norm_pow, hz]
    refine (mul_le_mul_of_nonneg_left
      (norm_matSeries_coeff_le (by positivity) hf hb i) (by positivity)).trans ?_
    rw [mul_pow, one_div, inv_pow]
    apply le_of_eq
    field_simp
  · rw [show b - (l:ℝ)/2 = b + (l:ℝ)*(-1/2) by ring,
      exp_add, exp_add, exp_nat_mul, div_eq_mul_inv]
    have h1 : 1/2 ≤ exp (-1/2) := by linarith only [add_one_le_exp (-1/2)]
    have h2 : (1 - 1/2)⁻¹ ≤ exp 1 := by linarith only [add_one_le_exp 1]
    gcongr

theorem readout_paid {z : ℂ} (hz : ‖z‖ = r) (hr₁ : exp (-a) ≤ r) (hr₂ : r ≤ 1) :
    Paid (p*a + q) (readout p q z) := by
  have ha : 0 ≤ a := neg_nonpos.mp (exp_le_one_iff.mp (hr₁.trans hr₂))
  refine (Paid.entries (a := p*a) ?_).mono ?_
  swap
  · rw [Fintype.card_fin]
    exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity) fee_le)
  intro i j
  rw [readout, vecMulVec_apply, norm_mul, norm_inv, norm_pow, norm_pow, hz, ← inv_pow,
    exp_nat_mul]
  have hr := (exp_pos _).trans_le hr₁
  refine (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hr.le hr₂)).trans ?_
  have h : r⁻¹ ≤ exp a := by
    simpa only [one_div, exp_neg, inv_inv] using (one_div_le_one_div_of_le (exp_pos _) hr₁)
  exact (pow_le_pow_left₀ (by positivity) h _).trans
    (pow_le_pow_right₀ (one_le_exp ha) i.isLt.le)

/-- Recover a rectangular convolution up to rank and small error, by sampling a
circle. The cost in rank is linear in the required oversampling (itself linear
in the precision). No control on low-rank factorizations or their variation
around the circle is needed. -/
theorem pert_conv (hr₁ : exp (-a) ≤ r) (hr₂ : r ≤ 1)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 (2*r)))
    (hb : ∀ z ∈ sphere 0 (2*r), ‖f z‖ ≤ exp b)
    (h : ∀ z ∈ sphere 0 r, Pert s e (f z) 0)
    (q : ℕ) (hl : p ≤ l) (he : b - l/2 + 1 ≤ e) :
    Pert (((l:ℝ) + q + 1) * s) (p*a + q + (e+1))
      (conv p q (matSeries 0 f)) 0 := by
  have hr := (exp_pos _).trans_le hr₁
  have hz : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  let n := l + q + 1
  let := Fintype.ofFinite (μ n)
  have hn := (Complex.isPrimitiveRoot_exp n (by simp [n])).card_rootsOfUnity
  rw [Nat.card_eq_fintype_card] at hn
  have hc : (Fintype.card (μ n) : ℝ) = l + q + 1 := by exact_mod_cast hn
  rw [conv_eq_samples hl (Nat.le_succ (l+q)) hz, ← hc]
  refine Pert.average fun w => ?_
  have hw : ‖(r * w.val : ℂ)‖ = r := by
    rw [norm_mul, (RootGrid.of_fin_order w).norm_eq_one, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr]

  have hw' := (Pert.pay ((partialEval_error hr hf hb hw l).mono he)).trans
    (h _ (mem_sphere_zero_iff_norm.mpr hw))
  have hrank : LowRank 1 (readout p q (r * w.val)) := LowRank.vecMulVec ..
  simpa only [one_mul, zero_add, kronecker_zero] using
    ((hw'.mono le_rfl (add_le_add le_rfl fee_le)).kron_left hrank
      (readout_paid hw hr₁ hr₂))

end Sampling
end OAI.NumberTheory.Transcendence.MumfordTate.L

/-! ## Change of gauge for gates -/

namespace OAI.NumberTheory.Transcendence.MumfordTate.L
open Matrix MatrixApprox
open scoped Kronecker Polynomial PowerSeries

theorem asSeries_kronOne {I J U R : Type} [CommSemiring R] [DecidableEq U]
    (A : Matrix I J R[X]) :
    asSeries (A ⊗ₖ (1 : Matrix U U R[X])) = asSeries A ⊗ₖ 1 := by
  ext i j : 1
  by_cases h : i.2 = j.2 <;> simp [one_apply, h]

theorem deg_kronOne {I J U R : Type} [CommSemiring R] [DecidableEq U]
    {A : Matrix I J R[X]} {d : ℕ} (h : ∀ i j, (A i j).natDegree ≤ d)
    (i j) : ((A ⊗ₖ (1 : Matrix U U R[X])) i j).natDegree ≤ d := by
  by_cases e : i.2 = j.2 <;> simp [one_apply, e, h]

namespace Tape

variable {K : Type} [NormedField K] {d m q : ℕ} {B a r e : ℝ}

theorem pert_sandwich_bridge {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (t : Tape K) {i : ℕ} (hi : (Fintype.card I:ℝ) ≤ B) (hj : (Fintype.card J:ℝ) ≤ B)
    (hs : Paid a (t.shifts m i t.depth))
    {F G : Matrix J I K⟦X⟧}
    {P : Matrix I I K[X]} {Q : Matrix J J K[X]}
    (hp : ∀ u v, (P u v).natDegree ≤ d) (hq : ∀ u v, (Q u v).natDegree ≤ d)

    (h : Pert r e (conv (t.len m t.depth) m (G * asSeries P))
      (conv (t.len m t.depth) m (asSeries Q * F))) :
    Pert (r + (1 + 2*t.depth) * d * B) (a + e)
      (t.sandwich m i G * conv m m (asSeries P))
      (conv m m (asSeries Q) * t.sandwich m i F) := by
  have hsand : Pert r (a+e)
      (t.sandwich m i (G * asSeries P)) (t.sandwich m i (asSeries Q * F)) :=
    h.left (hs.kron_one J)
  refine (Pert.low_trans (t.lowRank_sandwich_right _ _ _ _ hp)
    (hsand.trans_low (t.lowRank_sandwich_left _ _ _ hq F).sub_symm)).mono ?_ le_rfl
  rw [show r + (1 + 2 * t.depth) * d * B =
    d*B + (r + t.depth*(2 * (d*B))) by ring]
  gcongr

variable {S M : ℕ → Type} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
  [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]

/-- A polynomial change of gauge intertwines two tapes up to spill ranks plus the
station defects. The gauge need only have an *approximate* left inverse at the
final endpoint. -/
theorem pert_bridge (t : Tape K) (hcap : Cap S M q B)
    {F G : Steps S M K⟦X⟧}
    (hs : ∀ i < q, Paid a (t.shifts m i t.depth))
    (hf : ∀ i < q, Paid a (t.sandwich m i (F i)))
    (hg : ∀ i < q, Paid a (t.sandwich m i (G i)))
    (P : ∀ i, Matrix (S i) (S i) K[X])
    (hp : ∀ i ≤ q, ∀ u v, (P i u v).natDegree ≤ d)
    (h : ∀ i < q, Pert r e
      (conv (t.len m t.depth) m (G i * (asSeries (P i) ⊗ₖ 1)))
      (conv (t.len m t.depth) m ((asSeries (P (i+1)) ⊗ₖ 1) * F i)))
    (ha : 0 ≤ a) {s : ℝ} (hs₀ : 0 ≤ s)
    {C : Matrix (Fin m × S q) (Fin m × S q) K} (hc : Paid a C)
    (hret : Pert (s * Fintype.card (S q)) e (C * conv m m (asSeries (P q))) 1) :
    Pert (q * (r + (1 + 2*t.depth) * d * B) + s*B) ((a+fee K) * (q+1) + e)
      (t.gate m q F)
      (warped C (t.gate m q G) (conv m m (asSeries (P 0)))) := by
  have hf' : Paid (a*q) (t.gate m q F) :=
    (Paid.steps (X := fun i => Fin m × S i × M i) hf).layout
  have hall := (Pert.ladder (X := fun i => Fin m × S i × M i)
    (Y := fun i => Fin m × S i × M i)
    (fun i => conv m m (asSeries (P i ⊗ₖ 1)))
    (fun i hi => t.pert_sandwich_bridge (hcap _ hi.le) (hcap _ hi) (hs i hi)
      (deg_kronOne (hp _ hi.le)) (deg_kronOne (hp _ hi))
      (r := r) (e := e) (by simp only [asSeries_kronOne]; exact h i hi))
    hg hf).layout
  simp only [layout_mul, asSeries_kronOne, layout_conv_tensor_one] at hall
  rw [warped, Matrix.mul_assoc,
    show (a+fee K) * (q+1) + e = (a + ((a+fee K)*q - (a-(a+e)))) + fee K by ring]
  refine Pert.symm ((hall.left (hc.kron_one _)).trans ?_)
  have hk := hret.kron_right
    (LowRank.width (1 : Matrix (M q) (M q) K)) Paid.one
  rw [kronMulOne, one_kronecker_one, add_zero] at hk
  have hkr := hk.right hf'
  rw [Matrix.mul_assoc, Matrix.one_mul, mul_assoc, ← Nat.cast_mul, ← Fintype.card_prod] at hkr
  refine hkr.mono (mul_le_mul_of_nonneg_left (hcap q le_rfl) hs₀) ?_
  linarith only [ha, mul_nonneg (fee_nonneg (K := K)) (Nat.cast_nonneg q)]

end Tape

variable {I K : Type} [Field K] [Fintype I] [DecidableEq I]

theorem lowRank_conv_poly_inv {m d : ℕ} (A : Matrix I I K[X])
    (ha : ∀ i j, (A i j).natDegree ≤ d) (x : K)
    (C : Matrix (Fin m × I) (Fin m × I) K)
    (hc : C * conv m m (asSeries (move x A)) = 1) :
    LowRank (d * Fintype.card I)
      ((shiftMatrix m m (-x) ⊗ₖ 1) * C * (shiftMatrix m m x ⊗ₖ 1) *
          conv m m (asSeries A) - 1) := by
  have h := (lowRank_shift_poly m m x A ha).sub_left C
  rw [← Matrix.mul_assoc C (conv m m _), hc, Matrix.one_mul] at h
  have h' := h.sub_left (shiftMatrix m m (-x) ⊗ₖ (1 : Matrix I I K))
  rw [← kronMulOne, shiftMatrix_neg_mul, one_kronecker_one] at h'
  simpa only [Matrix.mul_assoc] using h'

end OAI.NumberTheory.Transcendence.MumfordTate.L
