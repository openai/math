module

public import OAI.NumberTheory.Transcendence.MumfordTate.L.Stretch
public import OAI.NumberTheory.Transcendence.MumfordTate.L.Pert

/-!
# Interlacing jets through a change of centers

The first part of Frobenius stretch: a stack of short tapes agrees (up to
controlled rank and precision) with a stretched tape with stations at
the Frobenius argument. For the shortening operations this needs center
congruence and a little length loss proportional to precision: the tail
being discarded at the old center is divisible by a high power of
`X ^ P - old`, where `P = p ^ ℓ`. After translating to the new center,
each choice of a term of degree < P in this power gains divisibility by p.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MumfordTate.L.Stretch
open Matrix MatrixApprox Compiler Real
open scoped Kronecker Polynomial PowerSeries

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ℂ_[p]


theorem pLog_pos : 0 < log p :=
  Real.log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)

theorem expLoss (j : ℕ) : rexp (0 - log p * j) = (p : ℝ)⁻¹ ^ j := by
  rw [zero_sub, exp_neg, mul_comm, exp_nat_mul,
    Real.exp_log (by exact_mod_cast (Fact.out : p.Prime).pos), inv_pow]

variable {ℓ P m n l m' n' l' : ℕ}

section Binomial
open Polynomial
open IsUltrametricDist

def bin (P : ℕ) (x y : K) (r k : ℕ) : K[X] :=
  (X + C y) ^ r * ((X + C y) ^ P + C (-x)) ^ k

variable {x y : ℂ_[p]}

private lemma binBase (hy : ‖y‖ ≤ 1) (r i : ℕ) :
    ‖((X + C y) ^ r).coeff i‖ ≤ 1 := by
  rw [coeff_X_add_C_pow, norm_mul, norm_pow]
  exact ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hy)).trans
      (norm_natCast_le_one ..))

theorem bin_low (hy : ‖y‖ ≤ 1)
    (hc : ‖y ^ (p ^ ℓ) - x‖ ≤ (p : ℝ)⁻¹) (hi : n < p ^ ℓ) :
    ‖((X + C y) ^ (p ^ ℓ) + C (-x)).coeff n‖ ≤ (p : ℝ)⁻¹ := by
  rw [coeff_add, coeff_X_add_C_pow, coeff_C]
  by_cases h : n = 0
  · simpa [h, sub_eq_add_neg] using hc
  obtain ⟨a, ha⟩ := (Fact.out : p.Prime).dvd_choose_pow h hi.ne
  have hp : ‖(p : K)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap', Padic.norm_p]
  rw [ite_eq_right h, add_zero, ha, Nat.cast_mul, norm_mul, norm_mul, hp, norm_pow]
  rw [mul_left_comm]
  exact mul_le_of_le_one_right (by positivity)
    (((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hy)).trans
      (norm_natCast_le_one ..)))

theorem coeff_bin (hy : ‖y‖ ≤ 1) (hc : ‖y ^ (p ^ ℓ) - x‖ ≤ (p : ℝ)⁻¹)
    (r k j : ℕ) (h : j = 0 ∨ n + p ^ ℓ * j ≤ p ^ ℓ * k) :
    ‖(bin (p ^ ℓ) x y r k).coeff n‖ ≤ (p : ℝ)⁻¹ ^ j := by
  have pos : 0 < p ^ ℓ := pow_pos (Fact.out : p.Prime).pos _
  induction k generalizing n j with
  | zero =>
    have : j = 0 := by
      by_contra! hne
      have := Nat.mul_pos pos (Nat.pos_of_ne_zero hne)
      omega
    simpa [bin, this] using binBase hy r n
  | succ k ih =>
    rw [bin, pow_succ _ k, ← mul_assoc, ← bin, coeff_mul]
    refine norm_sum_le_of_forall_le_of_nonneg (by positivity) ?_
    rintro ⟨s,t⟩ hs
    rw [norm_mul]
    have he : s + t = n := by simpa using hs
    rw [Nat.mul_succ] at h
    rcases lt_or_ge t (p ^ ℓ) with ht|ht
    · have hb := bin_low hy hc ht
      cases j with
      | zero =>
        exact (mul_le_of_le_one_right (by positivity)
          (hb.trans (inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)))).trans
          (ih _ (.inl rfl))
      | succ j =>
        rw [pow_succ]
        rw [Nat.mul_succ] at h
        exact mul_le_mul (ih _ (.inr (by omega))) hb (by positivity) (by positivity)
    · dsimp
      rw [coeff_add, coeff_C, ite_eq_right (show t ≠ 0 by omega), add_zero]
      exact (mul_le_of_le_one_right (by positivity) (binBase hy _ _)).trans
        (ih _ (by omega))

theorem coeff_bin_eq (x y : K) (P r i : ℕ) (k : Fin n) :
    (bin P x y r k).coeff i =
      ∑ j : Fin n, (((r + P * (j:ℕ)).choose i : K) * y ^ (r + P * (j:ℕ) - i)) *
        shiftMatrix n n (-x) j k := by
  rw [bin, add_pow _ _ k.val, Finset.mul_sum, finsetSum_coeff]
  simp only [shiftMatrix, of_apply]
  rw [Fin.sum_univ_eq_sum_range
      (fun j => (((r + P * j).choose i : K) * y ^ (r + P * j - i)) *
        ((k.val.choose j : K) * (-x) ^ (k.val - j))), ← Finset.sum_subset (s₁ := Finset.range (k.val + 1))
    (Finset.range_mono (show k.val + 1 ≤ n by omega))]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [← map_natCast C, ← map_pow C, ← mul_assoc, ← mul_assoc,
      ← pow_mul, ← pow_add, coeff_mul_C, coeff_mul_C, coeff_X_add_C_pow]
    ring
  · intro j _ hj
    rw [Finset.mem_range] at hj
    rw [Nat.choose_eq_zero_of_lt (show k.val < j by omega)]
    simp

end Binomial

section Blow

def lace (h : n' = P * n) : Fin P × Fin n ≃ Fin n' :=
  (Equiv.prodComm ..).trans (finProdFinEquiv.trans (finCongr ((mul_comm n P).trans h.symm)))

theorem lace_val (h : n' = P * n) (r : Fin P) (j : Fin n) :
    (lace h (r, j)).val = r + P * (j:ℕ) := rfl

section Stretch
variable {I J T I' J' T' : Type}
  (f : Fin P × I ≃ I') (g : Fin P × J ≃ J') (h : Fin P × T ≃ T')

def blow (A : Matrix I J K) : Matrix I' J' K :=
  ((1 : Matrix (Fin P) (Fin P) K) ⊗ₖ A).submatrix f.symm g.symm

theorem blow_apply (A : Matrix I J K) (r i s j) :
    blow f g A (f (r, i)) (g (s, j)) = if r = s then A i j else 0 := by
  simp [blow, one_apply]

theorem mul_blow [Fintype I] [Fintype I'] (B : Matrix T I' K) (A : Matrix I J K) (i r j) :
    (B * blow f g A) i (g (r, j)) = ∑ k, B i (f (r, k)) * A k j := by
  rw [Matrix.mul_apply, ← Equiv.sum_comp f, Fintype.sum_prod_type_right]
  simp [blow_apply]

theorem blow_mul [Fintype J] [Fintype J']
    (A : Matrix I J K) (B : Matrix J T K) :
    blow f h (A * B) = blow f g A * blow g h B := by
  rw [blow, blow, blow, submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.one_mul]

@[simp] theorem blow_one [DecidableEq I] [DecidableEq I'] :
    blow (p := p) f f 1 = 1 := by
  simp [blow]

theorem paid_blow [Fintype I] [Fintype J] [Fintype I'] [Fintype J']
    {A : Matrix I J K} (ha : Paid 0 A) : Paid 0 (blow f g A) := by
  simpa [blow] using (Paid.one.kron ha).submatrix f.symm g.symm.injective

end Stretch

theorem kernel (hn : n' = P * n) (x y : K) (i : Fin m') (r : Fin P) (k : Fin n) :
    (shiftMatrix m' n' y * blow (lace hn) (lace hn) (shiftMatrix n n (-x)))
      i (lace hn (r, k)) = (bin P x y r k).coeff i := by
  rw [mul_blow, coeff_bin_eq]
  rfl

theorem kernel_clip (hm : m' = P * m) (hn : n' = P * n) (x y : K)
    (i : Fin m') (r : Fin P) (k : Fin n) :
    (shiftMatrix m' m' y * blow (lace hm) (lace hn) (trim m n x) *
        blow (lace hn) (lace hn) (shiftMatrix n n (-x)))
      i (lace hn (r, k)) = if k.val < m then (bin P x y r k).coeff i else 0 := by
  rw [Matrix.mul_assoc, ← blow_mul, trim, Matrix.mul_assoc,
    shiftMatrix_mul_shiftMatrix _ le_rfl, add_neg_cancel,
    blow_mul _ (lace hm), ← Matrix.mul_assoc, mul_blow]
  simp_rw [kernel, shiftMatrix_zero_apply]
  split
  · rename_i h
    rw [Finset.sum_eq_single (⟨k,h⟩ : Fin m)]
    · simp
    · intro b _ hb
      rw [ite_eq_right (fun e => hb (Fin.ext e)), mul_zero]
    · simp
  · exact Finset.sum_eq_zero fun b _ => by rw [ite_eq_right (by omega), mul_zero]

end Blow

theorem pert_tail {e : ℝ} {d : ℕ} {A B : Matrix (Fin m) (Fin n) K}
    (h : ∀ i : Fin m, i.val + d ≤ m → ∀ j, ‖A i j - B i j‖ ≤ exp e) :
    Pert d e A B := by
  refine ⟨Matrix.of fun i j => if i.val + d ≤ m then A i j else B i j, ?_, ?_⟩
  · refine (LowRank.of_rows (fun i => ¬ i.val + d ≤ m) ?_).mono ?_
    · intro i j hi
      simp [not_not.mp hi]
    · rw [Nat.cast_le]
      apply le_trans _ (Fintype.card_fin d).le
      refine Fintype.card_le_of_injective (fun i => ⟨m - i.val.val - 1, by have := i.2; omega⟩) ?_
      intro i j he
      have := congrArg Fin.val he
      dsimp at this
      exact Subtype.ext (Fin.ext (by omega))
  · rw [Paid.ultra]
    intro i j
    rw [Matrix.sub_apply, of_apply]
    split
    · exact h i ‹_› j
    · rw [sub_self, norm_zero]; exact (exp_pos _).le

theorem paid_shift {x : K} (hx : ‖x‖ ≤ 1) : Paid 0 (shiftMatrix m n x) := by
  simpa [fee_free] using Paid.shiftMatrix m n (x := x) (a := 0) le_rfl (by simpa using hx)

theorem paid_trim {x : K} (hx : ‖x‖ ≤ 1) : Paid 0 (trim m n x) := by
  simpa [fee_free] using Paid.trim m n (x := x) (a := 0) le_rfl (by simpa using hx)

theorem trim_blow (hm : m' = p ^ ℓ * m) (hn : n' = p ^ ℓ * n)
    {x y : K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hc : ‖y ^ (p ^ ℓ) - x‖ ≤ (p : ℝ)⁻¹) (j : ℕ) :
    Pert (p ^ ℓ * j) (0 - log p * j)
      (blow (lace hm) (lace hn) (trim m n x)) (trim m' n' y) := by
  have h : Pert ((p ^ ℓ * j : ℕ) : ℝ) (0 - log p * j)
      (shiftMatrix m' m' y * trim m' n' y *
        blow (lace hn) (lace hn) (shiftMatrix n n (-x)))
      (shiftMatrix m' m' y * blow (lace hm) (lace hn) (trim m n x) *
        blow (lace hn) (lace hn) (shiftMatrix n n (-x))) := by
    refine pert_tail fun i hi k => ?_
    obtain ⟨⟨r,k⟩, rfl⟩ := (lace hn).surjective k
    rw [kernel_clip, shiftMatrix_mul_trim, kernel]
    split
    · rw [sub_self, norm_zero]; positivity
    · rename_i h
      rw [sub_zero, expLoss]
      exact coeff_bin hy hc _ _ _ (.inr ((hi.trans_eq hm).trans
        (Nat.mul_le_mul_left _ (not_lt.mp h))))
  have h' := h.right (paid_blow (lace hn) (lace hn) (paid_shift hx))
  simp only [Matrix.mul_assoc, ← blow_mul, shiftMatrix_neg_mul, blow_one, Matrix.mul_one] at h'
  have h'' := h'.symm.left (paid_shift (m := m') (x := -y) (by simpa))
  simpa [← Matrix.mul_assoc] using h''

variable {q i : ℕ} {t u : Tape ℂ_[p]}

theorem len (pair : Tape.PPair t u q ℓ) (hm : m' = p ^ ℓ * m) (l : ℕ) :
    u.len m' l = p ^ ℓ * t.len m l := by
  cases l
  · exact hm
  · rw [Tape.len_succ, Tape.len_succ, pair.size, hm]
    ring

theorem paid_shifts (m : ℕ) (h : ∀ j < l, ‖u.center i j‖ ≤ 1) :
    Paid 0 (u.shifts m i l) := by
  induction l with
  | zero => rw [Tape.shifts]; exact Paid.one
  | succ l ih =>
    rw [Tape.shifts]
    exact ((ih (fun j hj => h j (by omega))).mul (paid_trim (h _ (by omega)))).mono (by norm_num)

theorem shifts_blow (pair : Tape.PPair t u q ℓ)
    (hi : i < q) (hl : l ≤ t.depth) (hm : m' = p ^ ℓ * m) (j : ℕ) :
    Pert (l * (p ^ ℓ * j)) (0 - log p * j)
      (blow (lace hm) (lace (len pair hm l)) (t.shifts m i l))
      (u.shifts m' i l) := by
  induction l with
  | zero =>
    rw [Tape.shifts, Tape.shifts, blow_one, Nat.cast_zero, zero_mul]
    exact Pert.refl
  | succ l ih =>
    rw [Tape.shifts, Tape.shifts, blow_mul _ (lace (len pair hm l)), Nat.cast_succ, add_mul, one_mul]
    have hy := pair.new i hi l hl
    exact (Pert.mul (mul_nonneg pLog_pos.le (Nat.cast_nonneg j))
      (ih (by omega)) (trim_blow _ _ (pair.old i hi _ hl) hy (pair.congr i hi _ hl) j)
      (paid_shifts _ (fun s hs => pair.new i hi s (by omega)))
      (paid_trim hy)).mono le_rfl (by simp [fee_free])

variable {I J : Type}

def comb (h : m' = P * m) (I : Type) : Fin P × Fin m × I ≃ Fin m' × I :=
  (Equiv.prodAssoc ..).symm.trans ((lace h).prodCongr (.refl _))

theorem comb_apply (h : m' = P * m) (r i) (j : I) :
    comb h I (r,i,j) = (lace h (r,i), j) := rfl

theorem blow_kron (hm : m' = P * m) (hn : n' = P * n) (A : Matrix (Fin m) (Fin n) K)
    (B : Matrix I J K) :
    blow (comb hm I) (comb hn J) (A ⊗ₖ B) = blow (lace hm) (lace hn) A ⊗ₖ B := by
  ext i j
  obtain ⟨⟨r,i,a⟩, rfl⟩ := (comb hm I).surjective i
  obtain ⟨⟨s,j,b⟩, rfl⟩ := (comb hn J).surjective j
  rw [blow_apply]
  simp [comb_apply, blow_apply]

theorem blow_conv (hp : P ≠ 0)
    (hm : m' = P * m) (hn : n' = P * n) (A : Matrix I J K⟦X⟧) :
    blow (comb hm I) (comb hn J) (conv m n A) =
      conv m' n' (A.map (PowerSeries.expand P hp)) := by
  ext i j
  obtain ⟨⟨r,i,a⟩, rfl⟩ := (comb hm I).surjective i
  obtain ⟨⟨s,j,b⟩, rfl⟩ := (comb hn J).surjective j
  rw [blow_apply]
  simp only [comb_apply, conv, of_apply, lace_val, Matrix.map_apply]
  split
  · subst s
    simp only [Nat.add_le_add_iff_left, Nat.mul_le_mul_left_iff (Nat.pos_of_ne_zero hp),
      Nat.add_sub_add_left, ← Nat.mul_sub, PowerSeries.coeff_expand_mul]
  · by_cases h : s.val + P * j.val ≤ r.val + P * i.val
    · erw [ite_eq_left h, PowerSeries.coeff_expand, ite_eq_right]
      rename_i hrs
      rw [← Nat.modEq_iff_dvd' h]
      simpa [Nat.ModEq, Nat.mod_eq_of_lt, Fin.ext_iff] using Ne.symm hrs
    · erw [ite_eq_right h]

/-- Station coefficient bound. -/
def Cost (a : ℝ) (A : Matrix I J K⟦X⟧) : Prop :=
  ∀ i j n, ‖PowerSeries.coeff n (A i j)‖ ≤ exp a

variable {a : ℝ} {A : Matrix I J ℂ_[p]⟦X⟧}

theorem Cost.conv (h : Cost a A) [Fintype I] [Fintype J] (m n : ℕ) :
    Paid a (conv m n A) := by
  rw [Paid.ultra]
  intro i j
  rw [L.conv, of_apply]
  split
  · exact h _ _ _
  · rw [norm_zero]; positivity

theorem Cost.sandwich [Fintype I] [Fintype J] [DecidableEq I] (h : Cost a A)
    (m : ℕ) (hc : ∀ j < u.depth, ‖u.center i j‖ ≤ 1) :
    Paid a (u.sandwich m i A) :=
  (((paid_shifts _ hc).kron_one I).mul (h.conv _ _)).mono (by simp)

/-- Expand variables by `p ^ ℓ`. -/
def pull (ℓ : ℕ) (A : Matrix I J K⟦X⟧) :=
  A.map (PowerSeries.expand (p ^ ℓ) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))

theorem Cost.pull (h : Cost a A) (ℓ : ℕ) : Cost a (pull ℓ A) := by
  intro i j n
  rw [Stretch.pull, Matrix.map_apply, PowerSeries.coeff_expand]
  split
  · exact h _ _ _
  · rw [norm_zero]; positivity

theorem sandwich_blow [Fintype I] [Fintype J] [DecidableEq I]
    (pair : Tape.PPair t u q ℓ)
    (hi : i < q) (hm : m' = p ^ ℓ * m) (j : ℕ) (ha : Cost a A) :
    Pert (t.depth * (p ^ ℓ * j) * Fintype.card I) (a - log p * j)
      (blow (comb hm I) (comb hm J) (t.sandwich m i A))
      (u.sandwich m' i (pull ℓ A)) := by
  rw [Tape.sandwich, Tape.sandwich, ← pair.depth, blow_mul _ (comb (len pair hm _) I),
    blow_kron, blow_conv (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  exact (((shifts_blow pair hi le_rfl hm j).kron_right (LowRank.width _) Paid.one).right
    ((ha.pull ℓ).conv _ _)).mono le_rfl (by linarith)

section Exec
variable {V : ℕ → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  {F : ∀ i, Matrix (V (i+1)) (V i) ℂ_[p]⟦X⟧}

theorem blow_exec (hm : m' = p ^ ℓ * m) :
    blow (comb hm _) (comb hm _) (t.exec m q F) =
      msteps (V := fun i => Fin m' × V i)
        (fun i => blow (comb hm _) (comb hm _) (t.sandwich m i (F i))) q := by
  induction q with
  | zero => rw [Tape.exec_zero, msteps, blow_one]
  | succ q ih => rw [Tape.exec_succ, msteps, ← ih, ← blow_mul]

theorem exec_blow (pair : Tape.PPair t u q ℓ) (hm : m' = p ^ ℓ * m) (j : ℕ)
    {B : ℝ} (hb : ∀ i ≤ q, (Fintype.card (V i) : ℝ) ≤ B)
    (ha : ∀ i < q, Cost a (F i)) :
    Pert (q * (t.depth * (p ^ ℓ * j) * B)) (a * q - log p * j)
      (blow (comb hm _) (comb hm _) (t.exec m q F))
      (u.exec m' q (fun i => pull ℓ (F i))) := by
  rw [blow_exec, Tape.exec,
    show a * q - log p * j = (a + 2 * fee K) * q - (a - (a - log p * j)) by simp [fee_free]]
  refine Pert.steps (sub_le_self _ (mul_nonneg pLog_pos.le (Nat.cast_nonneg _))) ?_ ?_
  · intro i hi
    exact (sandwich_blow pair hi hm j (ha i hi)).mono
      (mul_le_mul_of_nonneg_left (hb _ hi) (by positivity)) le_rfl
  · intro i hi
    exact ((ha i hi).pull ℓ).sandwich _ (by rw [← pair.depth]; exact pair.new i hi)

end Exec

variable {S M : ℕ → Type} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
  [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]

theorem gates_stack (pair : Tape.PPair t u q ℓ) (hm : m' = p ^ ℓ * m) (j : ℕ)
    {B : ℝ} (hb : Cap S M q B)
    {F G : Steps S M K⟦X⟧} (ha : ∀ i < q, Cost a (F i))
    {s e : ℝ} (he : a * q - log p * j ≤ e)
    (h : ∃ L R, Pert s e (u.gate m' q (fun i => pull ℓ (F i))) (warp L R (u.gate m' q G))) :
    ∃ L R, Near (q * (t.depth * (p ^ ℓ * j) * B) + s) e
      (stack (fun _ : Fin (p ^ ℓ) => t.gate m q F)) (warp L R (u.gate m' q G)) := by
  obtain ⟨L, R, h⟩ := h
  have h₁ := (((exec_blow (V := fun i => S i × M i) pair hm j hb ha).layout.mono
    le_rfl he).trans h).near
  rw [fee_free, add_zero] at h₁
  refine ⟨L.submatrix (comb hm _) id, R.submatrix id (comb hm _), ?_⟩
  convert h₁.submatrix (Prod.map (comb hm _) id) (Prod.map (comb hm _) id) using 1
  · ext ⟨⟨r,i,a1⟩,b⟩ ⟨⟨s,k,a2⟩,c⟩
    rw [stack_apply]
    exact (blow_apply (comb hm (S q × M q)) (comb hm (S 0 × M 0))
      (t.exec m q (V := fun i => S i × M i) F) r (i,a1,b) s (k,a2,c)).symm
  · rfl

end OAI.NumberTheory.Transcendence.MumfordTate.L.Stretch
