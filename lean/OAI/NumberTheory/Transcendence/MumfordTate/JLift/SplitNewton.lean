module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Perfected additive polynomials and a tropical tie argument

We work with finite sums of multiples of integral (including negative)
iterates of Frobenius over an algebraically closed valued field.

First, some elementary Newton polygon lemmas.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.FF.Split

section Newton
open Polynomial IsUltrametricDist

variable {K : Type*} [NormedField K]
variable {r : ℝ}

/-- Weight on coefficients for a given radius. -/
def mag (r : ℝ) (f : K[X]) (i : ℕ) : ℝ := ‖f.coeff i‖ * r^i

def Peak (r : ℝ) (f : K[X]) (i : ℕ) :=
  0 < mag r f i ∧ ∀ j, j ≠ i → mag r f j < mag r f i

lemma Peak.maximal {f : K[X]} {i : ℕ} (hf : Peak r f i) (j : ℕ) :
    mag r f j ≤ mag r f i :=
  if h : j = i then h ▸ le_rfl else (hf.2 j h).le

lemma norm_sum_lt {V : Type*} [SeminormedAddCommGroup V] [IsUltrametricDist V]
    {I : Type*} {s : Finset I} {u : I → V} {a : ℝ} (ha : 0 < a)
    (h : ∀ i ∈ s, ‖u i‖ < a) :
    ‖∑ i ∈ s, u i‖ < a := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using ha
  obtain ⟨i, hi, hb⟩ := exists_norm_finsetSum_le_of_nonempty hs u
  exact hb.trans_lt (h i hi)

lemma norm_sum_focus {V : Type*} [SeminormedAddCommGroup V] [IsUltrametricDist V]
    {I : Type*} {s : Finset I} {u : I → V} {i : I} (hi : i ∈ s)
    (hp : 0 < ‖u i‖) (h : ∀ j ∈ s, j ≠ i → ‖u j‖ < ‖u i‖) :
    ‖∑ i ∈ s, u i‖ = ‖u i‖ := by
  classical
  have hm : ‖∑ j ∈ s.erase i, u j‖ < ‖u i‖ := norm_sum_lt hp (by
    intro j hj
    exact h j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1)
  rw [← Finset.sum_erase_add _ _ hi, norm_add_eq_max_of_norm_ne_norm hm.ne,
    max_eq_right hm.le]

lemma Peak.mul [IsUltrametricDist K] {f g : K[X]} {i j : ℕ} (hr : 0 < r)
    (hf : Peak r f i) (hg : Peak r g j) :
    Peak r (f*g) (i+j) := by
  let u (x : ℕ × ℕ) := f.coeff x.1 * g.coeff x.2
  have he (a b : ℕ) :
      ‖u (a,b)‖ = mag r f a * mag r g b / r^(a+b) := by
    rw [eq_div_iff (by positivity), pow_add]
    simp only [u, norm_mul, mag]
    ring
  have hp := mul_pos hf.1 hg.1
  have hn (k : ℕ) (x : ℕ × ℕ) (hx : x ∈ Finset.antidiagonal k) (hne : x ≠ (i,j)) :
      ‖u x‖ < mag r f i * mag r g j / r^k := by
    obtain ⟨a,b⟩ := x
    rw [← Finset.mem_antidiagonal.mp hx, he]
    refine div_lt_div_of_pos_right ?_ (by positivity)
    by_cases hb : b = j
    · subst b
      exact mul_lt_mul_of_pos_right (hf.2 _ (by simpa using hne)) hg.1
    exact mul_lt_mul_of_nonneg_of_pos' (hf.maximal _) (hg.2 _ hb)
      (by unfold mag; positivity) hf.1
  have hm : mag r (f*g) (i+j) = mag r f i * mag r g j := by
    rw [mag, coeff_mul, ← eq_div_iff (by positivity), ← he]
    refine norm_sum_focus (u := u) (i := (i,j)) (Finset.mem_antidiagonal.mpr rfl) ?_ ?_
    · rw [he]
      exact div_pos hp (by positivity)
    · rw [he]
      exact hn _
  rw [Peak, hm]
  refine ⟨hp, fun k hk => ?_⟩
  rw [mag, coeff_mul, ← lt_div_iff₀ (by positivity)]
  refine norm_sum_lt (div_pos hp (by positivity)) (fun x hx => hn _ x hx ?_)
  rintro rfl
  exact hk (Finset.mem_antidiagonal.mp hx).symm

lemma Peak.C {a : K} (ha : a ≠ 0) : Peak r (C a) 0 := by
  have hp := norm_pos_iff.mpr ha
  simp +contextual [Peak, mag, coeff_C, hp]

lemma peak_linear {a : K} (hr : 0 < r) (hr' : ‖a‖ ≠ r) :
    Peak r (X + C a) (if ‖a‖ < r then 1 else 0) := by
  split
  next h =>
    refine ⟨by simpa [mag] using hr, ?_⟩
    rintro (_|_|i) hn
    · simpa [mag] using h
    · exact (hn rfl).elim
    · simpa [mag, coeff_X] using hr
  next h =>
    have h' := lt_of_le_of_ne (not_lt.mp h) (Ne.symm hr')
    refine ⟨by simpa [mag] using hr.trans h', ?_⟩
    rintro (_|_|i) hn
    · exact (hn rfl).elim
    · simpa [mag] using h'
    · simpa [mag, coeff_X] using hr.trans h'

variable [IsUltrametricDist K] [IsAlgClosed K]

lemma exists_peak (hr : 0 < r) (f : K[X]) (hf : f ≠ 0) (P : Prop)
    (h : ∀ x : K, f.eval x = 0 → ‖x‖ ≠ r ∧ (P → r < ‖x‖)) :
    ∃ i, Peak r f i ∧ (P → i = 0) := by
  induction IsAlgClosed.splits f using Submonoid.closure_induction with
  | mem f hf' =>
    obtain (⟨a,rfl⟩|⟨a,rfl⟩) := hf'
    · exact ⟨0, .C (by simpa using hf), fun _ => rfl⟩
    specialize h (-a) (by simp)
    rw [norm_neg] at h
    exact ⟨_, peak_linear hr h.1, fun hp => ite_eq_right (h.2 hp).not_gt⟩
  | one =>
    exact ⟨0, by simpa using Peak.C (r := r) (one_ne_zero (α := K)), fun _ => rfl⟩
  | mul f g _ _ ihf ihg =>
    obtain ⟨i,hf₁,hf₂⟩ := ihf (left_ne_zero_of_mul hf) (fun x hx => h x (by simp [hx]))
    obtain ⟨j,hg₁,hg₂⟩ := ihg (right_ne_zero_of_mul hf) (fun x hx => h x (by simp [hx]))
    exact ⟨i+j, Peak.mul hr hf₁ hg₁, fun hp => by rw [hf₂ hp, hg₂ hp, zero_add]⟩

lemma hit_of_coefficient (hr : 0 < r) (f : K[X]) (h0 : f.coeff 0 = 0)
    {i : ℕ} (hi : i ≠ 0) {y : K} (hy : ‖y‖ ≤ mag r f i) :
    ∃ x, ‖x‖ ≤ r ∧ f.eval x = y := by
  by_contra! hn
  have h (x : K) (hx : (f - C y).eval x = 0) : r < ‖x‖ :=
    lt_of_not_ge (fun he => hn x he (by simpa [sub_eq_zero] using hx))
  have hne : f - C y ≠ 0 := fun e => by
    have := h 0 (by simp [e])
    rw [norm_zero] at this
    exact hr.asymm this
  obtain ⟨i', hp, he⟩ := exists_peak hr _ hne True (fun x hx => ⟨(h x hx).ne', fun _ => h x hx⟩)
  rw [he trivial] at hp
  have hlt : mag r f i < ‖y‖ := by
    simpa [mag, h0, coeff_C, hi] using hp.2 i hi
  exact hlt.not_ge hy

lemma root_of_tie (hr : 0 < r) (f : K[X]) {i j : ℕ} (hne : i ≠ j)
    {s : ℝ} (hs : 0 < s) (hi : mag r f i = s) (hj : mag r f j = s)
    (hh : ∀ k, mag r f k ≤ s) :
    ∃ x, ‖x‖ = r ∧ f.eval x = 0 := by
  by_contra! hn
  have hf : f ≠ 0 := fun h => hs.ne (by simpa [mag,h] using hi)
  obtain ⟨k, hp, _⟩ := exists_peak hr _ hf False
    (fun x hx => ⟨fun he => hn x he hx, False.elim⟩)
  by_cases h : i = k
  · subst k; exact (hp.2 j hne.symm).ne (hj.trans hi.symm)
  exact (hp.2 i h).not_ge ((hh k).trans_eq hi.symm)

end Newton

variable (p : ℕ) [Fact p.Prime]
variable {K : Type*} [NormedField K] [IsAlgClosed K] [CharP K p]

/-- Frobenius powers. -/
def fr (i : ℤ) : K ≃+* K :=
  (frobeniusEquiv K p) ^ i

lemma fr_zero (x : K) : fr p 0 x = x := by rw [fr, zpow_zero]; rfl

lemma fr_add (i j : ℤ) (x : K) : fr p (i+j) x = fr p i (fr p j x) := by
  simp only [fr, zpow_add]
  rfl

lemma fr_one (x : K) : fr p 1 x = x ^ p := by rw [fr, zpow_one]; rfl

lemma fr_nat (i : ℕ) (x : K) : fr p i x = x ^ (p^i) := by
  induction i with
  | zero => simp [fr_zero]
  | succ i ih => rw [Nat.cast_succ, add_comm, fr_add, fr_one, ih, ← pow_mul, pow_succ]

/-- Effect on radius. -/
def shift (i : ℤ) (r : ℝ) : ℝ := r ^ ((p : ℝ) ^ i)

omit [Fact p.Prime] in
lemma shift_zero (r : ℝ) : shift p 0 r = r := by simp [shift]

lemma prime_one_lt : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt

lemma shift_add (i j : ℤ) {r : ℝ} (hr : 0 ≤ r) :
    shift p (i+j) r = shift p i (shift p j r) := by
  unfold shift
  rw [zpow_add₀ (ne_of_gt (zero_lt_one.trans (prime_one_lt p))), mul_comm, Real.rpow_mul hr]

omit [Fact p.Prime] in
lemma shift_nat (i : ℕ) (r : ℝ) : shift p i r = r ^ (p ^ i) := by
  simp only [shift, zpow_natCast, ← Nat.cast_pow, Real.rpow_natCast]

omit [Fact p.Prime] in
lemma shift_mul (i : ℤ) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    shift p i (r*s) = shift p i r * shift p i s := Real.mul_rpow hr hs

omit [Fact p.Prime] in
lemma shift_pos (i : ℤ) {r : ℝ} (hr : 0 < r) : 0 < shift p i r :=
  Real.rpow_pos_of_pos hr _

omit [Fact p.Prime] in
lemma shift_nonneg (i : ℤ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ shift p i r :=
  Real.rpow_nonneg hr _

lemma shift_lt (i : ℤ) {r s : ℝ} (hr : 0 ≤ r) (h : r < s) : shift p i r < shift p i s :=
  Real.rpow_lt_rpow hr h (zpow_pos (zero_lt_one.trans (prime_one_lt p)) _)

omit [Fact p.Prime] in
lemma shift_le (i : ℤ) {r s : ℝ} (hr : 0 ≤ r) (h : r ≤ s) : shift p i r ≤ shift p i s :=
  Real.rpow_le_rpow hr h (by positivity)

lemma shift_large (i : ℤ) {r : ℝ} (hr : 1 < r) : 1 < shift p i r :=
  Real.one_lt_rpow hr (zpow_pos (zero_lt_one.trans (prime_one_lt p)) _)

lemma shift_continuous (i : ℤ) : Continuous (shift p i) := by
  have hp := zero_lt_one.trans (prime_one_lt p)
  exact continuous_id'.rpow_const (fun _ => .inr (by positivity))

lemma norm_fr (i : ℤ) (x : K) : ‖fr p i x‖ = shift p i ‖x‖ := by
  have ho : (∃ n : ℕ, i = ↑n) ∨ ∃ n : ℕ, i = -↑n := by
    rcases le_total 0 i with h | h
    · exact .inl ⟨i.toNat, by omega⟩
    · exact .inr ⟨(-i).toNat, by omega⟩
  obtain (⟨n,rfl⟩|⟨n,rfl⟩) := ho
  · rw [fr_nat, norm_pow, shift_nat]
  · calc
      _ = shift p (-↑n) (shift p n ‖fr p (-↑n) x‖) := by
        rw [← shift_add _ _ _ (norm_nonneg _), neg_add_cancel, shift_zero]
      _ = _ := by
        rw [shift_nat, ← norm_pow, ← fr_nat, ← fr_add, add_neg_cancel, fr_zero]

/-! ## Perfected additive polynomials -/

abbrev AddPoly (K : Type*) [Zero K] := ℤ →₀ K

namespace AddPoly

/-- Evaluation. -/
def atX (P : AddPoly K) (x : K) : K :=
  P.sum (fun i a => a * fr p i x)

/-- Weight. -/
def wt (P : AddPoly K) (r : ℝ) (i : ℤ) : ℝ :=
  ‖P i‖ * shift p i r

lemma atX_sub (P Q : AddPoly K) (x : K) :
    (P - Q).atX p x = P.atX p x - Q.atX p x := by
  unfold atX
  rw [Finsupp.sum_sub_index]
  simp [sub_mul]

/-- Pre-compose with Frobenius power. -/
def pre (P : AddPoly K) (j : ℤ) : AddPoly K :=
  Finsupp.equivMapDomain (Equiv.addRight j) P

lemma atX_pre (P : AddPoly K) (j : ℤ) (x : K) :
    (P.pre j).atX p x = P.atX p (fr p j x) := by
  simp [atX, pre, Finsupp.sum_equivMapDomain, fr_add]

omit [IsAlgClosed K] [CharP K p] in
lemma wt_pre (P : AddPoly K) (j : ℤ) {r : ℝ} (hr : 0 ≤ r) (i : ℤ) :
    (P.pre j).wt p r (i+j) = P.wt p (shift p j r) i := by
  simp [pre, wt, shift_add p _ _ hr]

/-- Post-compose with Frobenius power. -/
def post (P : AddPoly K) (j : ℤ) : AddPoly K :=
  Finsupp.equivMapDomain (Equiv.addLeft j)
    (Finsupp.mapRange (fr p j) (map_zero _) P)

lemma atX_post (P : AddPoly K) (j : ℤ) (x : K) :
    (P.post p j).atX p x = fr p j (P.atX p x) := by
  rw [post, atX, Finsupp.sum_equivMapDomain, Finsupp.sum_mapRange_index (by simp)]
  simp [atX, Finsupp.sum, fr_add]

lemma wt_post (P : AddPoly K) (j : ℤ) {r : ℝ} (hr : 0 ≤ r) (i : ℤ) :
    (P.post p j).wt p r (j+i) = shift p j (P.wt p r i) := by
  simp [post, wt, shift_add p _ _ hr, norm_fr, shift_mul p _ (norm_nonneg _) (shift_nonneg p _ hr)]

omit [Fact p.Prime] [IsAlgClosed K] [CharP K p] in
lemma mem_support {P : AddPoly K} {r : ℝ} {i : ℤ} (h : 0 < P.wt p r i) :
    i ∈ P.support := by
  simp only [Finsupp.mem_support_iff]
  intro hn
  simp [wt, hn] at h

open Polynomial

/-- Clear inverse powers by pre-composing with the j-th Frobenius. -/
def clear (P : AddPoly K) (j : ℤ) : K[X] :=
  ∑ i ∈ P.support, monomial (p ^ (i+j).toNat) (P i)

variable {P : AddPoly K} {j : ℤ} {r : ℝ}

lemma eval_clear (hj : ∀ i ∈ P.support, 0 ≤ i+j) (x : K) :
    (P.clear p j).eval x = P.atX p (fr p j x) := by
  rw [clear, eval_finsetSum]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [eval_monomial, ← fr_nat, Int.toNat_of_nonneg (hj i hi), fr_add]

section
omit [IsAlgClosed K] [CharP K p]
lemma index_inj (hj : ∀ i ∈ P.support, 0 ≤ i+j) :
    Set.InjOn (fun i => p ^ (i+j).toNat) ↑P.support := by
  intro i hi k hk he
  have ht : (i+j).toNat = (k+j).toNat :=
    (pow_right_strictMono₀ (Fact.out : p.Prime).one_lt).injective he
  have h₁ := hj i hi
  have h₂ := hj k hk
  omega

lemma mag_clear (hj : ∀ i ∈ P.support, 0 ≤ i+j) (hr : 0 ≤ r) {i : ℤ} (hi : i ∈ P.support) :
    mag (shift p (-j) r) (P.clear p j) (p ^ (i+j).toNat) = P.wt p r i := by
  rw [mag, ← shift_nat, Int.toNat_of_nonneg (hj i hi), ← shift_add _ _ _ hr, add_neg_cancel_right,
    clear, finsetSum_coeff, Finset.sum_eq_single_of_mem i hi, coeff_monomial, ite_eq_left rfl, wt]
  intro k hk hne
  rw [coeff_monomial, ite_eq_right (fun he => hne (index_inj p hj hk hi he))]

omit [Fact p.Prime] in
lemma coeff_clear_zero {n : ℕ} (hn : ∀ i ∈ P.support, p ^ (i+j).toNat ≠ n) :
    (P.clear p j).coeff n = 0 := by
  rw [clear, finsetSum_coeff]
  exact Finset.sum_eq_zero fun i hi => by rw [coeff_monomial, ite_eq_right (hn i hi)]

lemma clears (P : AddPoly K) : ∃ j, ∀ i ∈ P.support, 0 ≤ i+j := by
  obtain ⟨b, hb⟩ := P.support.bddBelow
  exact ⟨-b, fun i hi => sub_nonneg.mpr (hb hi)⟩
end

variable [IsUltrametricDist K]

lemma hit {i : ℤ} (hr : 0 < r) (hi : 0 < P.wt p r i)
    (y : K) (hy : ‖y‖ ≤ P.wt p r i) :
    ∃ x, ‖x‖ ≤ r ∧ P.atX p x = y := by
  obtain ⟨j, hj⟩ := clears P
  rw [← mag_clear p hj hr.le (mem_support p hi)] at hy
  obtain ⟨z,hz,hze⟩ := hit_of_coefficient (shift_pos p _ hr) _
    (coeff_clear_zero p fun _ _ => pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
    (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) hy
  rw [eval_clear p hj] at hze
  refine ⟨_, ?_, hze⟩
  rw [norm_fr]
  refine (shift_le p _ (norm_nonneg _) hz).trans ?_
  rw [← shift_add _ _ _ hr.le, add_neg_cancel, shift_zero]

lemma root {i k : ℤ} (hr : 0 < r) (hi : 0 < P.wt p r i)
    (hne : i ≠ k) (hk : P.wt p r i = P.wt p r k)
    (hm : ∀ j, P.wt p r j ≤ P.wt p r i) :
    ∃ x, ‖x‖ = r ∧ P.atX p x = 0 := by
  obtain ⟨j, hj⟩ := clears P
  have hi' := mem_support p hi
  have hk' := mem_support p (hi.trans_eq hk)
  obtain ⟨z,hz,hze⟩ := root_of_tie (shift_pos p (-j) hr) (P.clear p j)
    (fun he => hne (index_inj p hj hi' hk' he)) hi
    (mag_clear p hj hr.le hi') ((mag_clear p hj hr.le hk').trans hk.symm)
    (by
      intro n
      by_cases h : ∃ i ∈ P.support, p ^ (i+j).toNat = n
      · obtain ⟨a,ha,rfl⟩ := h
        rw [mag_clear p hj hr.le ha]
        exact hm a
      push Not at h
      rw [mag, coeff_clear_zero p h, norm_zero, zero_mul]
      exact hi.le)
  rw [eval_clear p hj] at hze
  refine ⟨_, ?_, hze⟩
  rw [norm_fr, hz, ← shift_add _ _ _ hr.le, add_neg_cancel, shift_zero]

/-! ## Bounds -/

def Bdd (P : AddPoly K) (r M : ℝ) := ∀ i, P.wt p r i ≤ M

open IsUltrametricDist

section
omit [IsAlgClosed K] [CharP K p]

omit [Fact p.Prime] [IsUltrametricDist K] in
lemma wt_nonneg (P : AddPoly K) (hr : 0 ≤ r) (i : ℤ) : 0 ≤ P.wt p r i :=
  mul_nonneg (norm_nonneg _) (shift_nonneg p _ hr)

omit [Fact p.Prime] [IsUltrametricDist K] in
lemma wt_mono (P : AddPoly K) {r' : ℝ} (hr : 0 ≤ r) (h : r ≤ r') (i : ℤ) :
    P.wt p r i ≤ P.wt p r' i :=
  mul_le_mul_of_nonneg_left (shift_le p _ hr h) (norm_nonneg _)

variable {p}

omit [Fact p.Prime] [IsUltrametricDist K] in
lemma Bdd.mono {m n : ℝ} (hP : Bdd p P r m) (h : m ≤ n) : Bdd p P r n :=
  fun i => (hP i).trans h

omit [Fact p.Prime] [IsUltrametricDist K] in
lemma Bdd.restrict {m r' : ℝ} (hP : Bdd p P r m) (hr' : 0 ≤ r') (h : r' ≤ r) :
    Bdd p P r' m :=
  fun i => (wt_mono p P hr' h i).trans (hP i)

omit [Fact p.Prime] in
lemma wt_sub {Q : AddPoly K} {i : ℤ} (hr : 0 ≤ r)
    (h : P.wt p r i ≠ Q.wt p r i) :
    (P - Q).wt p r i = max (P.wt p r i) (Q.wt p r i) := by
  have hne : ‖P i‖ ≠ ‖-(Q i)‖ := by
    rw [norm_neg]
    exact fun he => h (by simp [wt, he])
  rw [wt, Finsupp.sub_apply, sub_eq_add_neg, norm_add_eq_max_of_norm_ne_norm hne,
    norm_neg, max_mul_of_nonneg _ _ (shift_nonneg p _ hr)]
  rfl

end

variable {p} in
omit [IsUltrametricDist K] in
lemma Bdd.term {m : ℝ} (hP : Bdd p P r m) {x : K} (hx : ‖x‖ ≤ r) (i : ℤ) :
    ‖P i * fr p i x‖ ≤ m := by
  rw [norm_mul, norm_fr]
  exact hP.restrict (norm_nonneg _) hx i

variable {p} in
lemma Bdd.norm {m : ℝ} (hP : Bdd p P r m) {x : K} (hx : ‖x‖ ≤ r) :
    ‖P.atX p x‖ ≤ m := by
  have h0 := (norm_nonneg _).trans (hP.term hx 0)
  exact norm_sum_le_of_forall_le_of_nonneg h0 (fun i _ => hP.term hx i)

/-! ## Tropical argument -/

def StrictLead (P : AddPoly K) (r : ℝ) (i : ℤ) :=
  ∀ j, j ≠ i → P.wt p r j < P.wt p r i

variable {p}

omit [IsAlgClosed K] [CharP K p] [IsUltrametricDist K] in
lemma same_lead {a b : ℝ} {i : ℤ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hi : 0 < P.wt p a i) (hm : Bdd p P a (P.wt p a i))
    (h : ∀ t ∈ Set.Icc a b, Bdd p P t (P.wt p t i) → StrictLead p P t i) :
    StrictLead p P b i := by
  intro j hji
  by_contra! hn
  have hj : 0 < P.wt p b j := hi.trans_le ((wt_mono p P ha hab i).trans hn)
  have hj' := Finset.mem_erase.mpr ⟨hji, mem_support p hj⟩
  let s := P.support.erase i
  have hs : s.Nonempty := ⟨j,hj'⟩
  let u (t : ℝ) := s.sup' hs (P.wt p t)
  have hcont (k : ℤ) : Continuous fun t => P.wt p t k :=
    continuous_const.mul (shift_continuous p k)
  have hu : Continuous u := Continuous.finset_sup'_apply hs
    (f := fun k t => P.wt p t k) (fun k _ => hcont k)
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hab
    (hu.sub (hcont i)).continuousOn (show (0 : ℝ) ∈ _ from
    ⟨sub_nonpos.mpr (Finset.sup'_le hs _ (fun k _ => hm k)),
      sub_nonneg.mpr (hn.trans (Finset.le_sup' _ hj'))⟩)
  have he' : s.sup' hs (P.wt p t) = P.wt p t i := sub_eq_zero.mp he
  have hb : Bdd p P t (P.wt p t i) := by
    intro k
    by_contra! hg
    have hkm := mem_support p ((wt_nonneg p P (ha.trans ht.1) i).trans_lt hg)
    have hk : k ≠ i := by rintro rfl; exact irrefl _ hg
    exact hg.not_ge ((Finset.le_sup' (P.wt p t) (Finset.mem_erase.mpr ⟨hk,hkm⟩)).trans_eq he')
  obtain ⟨k,hk,hke⟩ := Finset.exists_mem_eq_sup' hs (P.wt p t)
  exact (h t ht hb k (Finset.mem_erase.mp hk).1).ne (hke.symm.trans he')

lemma hit_sub {Q : AddPoly K} {i j : ℤ} (hr : 0 < r) (hne : i ≠ j)
    (hP : StrictLead p P r i) (hQ : StrictLead p Q r j)
    (hp : 0 < max (P.wt p r i) (Q.wt p r j))
    (y : K) (hy : ‖y‖ ≤ max (P.wt p r i) (Q.wt p r j)) :
    ∃ x, ‖x‖ ≤ r ∧ (P-Q).atX p x = y := by
  rcases le_total (P.wt p r i) (Q.wt p r j) with h | h
  · have h' := (hP j hne.symm).trans_le h
    rw [max_eq_right h, ← max_eq_right h'.le, ← wt_sub hr.le h'.ne] at hp hy
    exact hit p hr hp y hy
  · have h' := (hQ i hne).trans_le h
    rw [max_eq_left h, ← max_eq_left h'.le, ← wt_sub hr.le h'.ne'] at hp hy
    exact hit p hr hp y hy

/-- Tropical dichotomy. Either we find a scale with the polynomial
mapping disk onto disk **and** having a root on the sphere, or the
twisted difference itself maps a disk onto an appropriate target disk. -/
theorem tropical {P : AddPoly K} {ρ B : ℝ} {k h : ℤ}
    (hρ : 0 < ρ) (hρ' : shift p k ρ ≤ ρ) (hB : 0 ≤ B) (hk : k ≠ -h)
    (hP : ∃ i, B < P.wt p (shift p k ρ) i) :
    (∃ r ∈ Set.Ioc 0 ρ, ∃ M > B, Bdd p P r M ∧
      (∀ y, ‖y‖ ≤ M → ∃ x, ‖x‖ ≤ r ∧ P.atX p x = y) ∧
      (∃ x, ‖x‖ = r ∧ P.atX p x = 0)) ∨
    (∃ M > B, Bdd p P ρ (shift p h M) ∧ Bdd p P (shift p k ρ) M ∧
      ∀ y, ‖y‖ ≤ M → ∃ x, ‖x‖ ≤ ρ ∧
        P.atX p (fr p k x) - fr p (-h) (P.atX p x) = y) := by
  have hr := shift_pos p k hρ
  obtain ⟨j,hj⟩ := hP
  have hj' := mem_support p (hB.trans_lt hj)
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image P.support (P.wt p (shift p k ρ)) ⟨j,hj'⟩
  have hiB := hj.trans_le (hi _ hj')
  have hi0 := hB.trans_lt hiB
  have hb : Bdd p P (shift p k ρ) (P.wt p (shift p k ρ) i) := by
    intro l
    by_contra! hl
    exact hl.not_ge (hi _ (mem_support p (hi0.trans hl)))
  apply or_iff_not_imp_left.mpr
  intro no
  have hs : ∀ r ∈ Set.Icc (shift p k ρ) ρ, Bdd p P r (P.wt p r i) → StrictLead p P r i := by
    intro r hrt hb' l hli
    by_contra! he
    have hB' := hiB.trans_le (wt_mono p P hr.le hrt.1 i)
    have hp := hr.trans_le hrt.1
    exact no ⟨r, ⟨hp, hrt.2⟩, _, hB', hb', hit p hp (hB.trans_lt hB'),
      root p hp (hB.trans_lt hB') hli.symm (le_antisymm he (hb' l)) hb'⟩
  have ha := hs _ ⟨le_rfl, hρ'⟩ hb
  have hc := same_lead hr.le hρ' hi0 hb hs
  let m := P.wt p ρ i
  let M := max (P.wt p (shift p k ρ) i) (shift p (-h) m)
  have hM : B < M := hiB.trans_le (le_max_left ..)
  refine ⟨M, hM, ?_, hb.mono (le_max_left ..), fun y hy => ?_⟩
  · have hm0 : 0 ≤ m := wt_nonneg p P hρ.le i
    have hm : m ≤ shift p h M := by
      rw [← shift_zero p m, ← add_neg_cancel h, shift_add _ _ _ hm0]
      exact shift_le p h (shift_nonneg p _ hm0) (le_max_right ..)
    intro l
    by_cases he : l = i
    · rw [he]; exact hm
    · exact (hc l he).le.trans hm
  have hu : StrictLead p (P.pre k) ρ (i+k) := by
    intro l hl
    rw [← sub_add_cancel l k, wt_pre p _ _ hρ.le, wt_pre p _ _ hρ.le]
    exact ha _ (by omega)
  have hv : StrictLead p (P.post p (-h)) ρ (-h+i) := by
    intro l hl
    rw [show l = -h + (l+h) by omega, wt_post p _ _ hρ.le, wt_post p _ _ hρ.le]
    exact shift_lt p _ (wt_nonneg p P hρ.le _) (hc _ (by omega))
  have he : max ((P.pre k).wt p ρ (i+k)) ((P.post p (-h)).wt p ρ (-h+i)) = M := by
    rw [wt_pre p _ _ hρ.le, wt_post p _ _ hρ.le]
  obtain ⟨x,hx,hxy⟩ := hit_sub hρ (by omega) hu hv (he.trans_gt (hB.trans_lt hM)) y (hy.trans_eq he.symm)
  rw [atX_sub, atX_pre, atX_post] at hxy
  exact ⟨x,hx,hxy⟩

end AddPoly

open Filter Topology

/-! ## Further elementary estimates -/

lemma tendsto_p_top : Tendsto (fun i : ℤ => (p : ℝ)^i) atTop atTop := by
  rw [tendsto_atTop]
  intro b
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt b (prime_one_lt p)
  rw [← zpow_natCast] at hn
  exact (eventually_ge_atTop (n : ℤ)).mono fun i hi =>
    hn.le.trans ((zpow_right_strictMono₀ (prime_one_lt p)).monotone hi)

lemma tendsto_p_bot : Tendsto (fun i : ℤ => (p : ℝ)^i) atBot (𝓝 0) := by
  simpa [Function.comp_def, zpow_neg] using (tendsto_p_top p).inv_tendsto_atTop.comp
    (tendsto_neg_atBot_atTop (G := ℤ))

lemma tendsto_shift_bot {r : ℝ} (hr : 0 < r) :
    Tendsto (fun i => shift p i r) atBot (𝓝 1) := by
  simpa [shift] using tendsto_const_nhds.rpow (tendsto_p_bot p) (Or.inl hr.ne')

lemma shift_mono {r : ℝ} (hr : 1 ≤ r) : Monotone fun i => shift p i r := fun _ _ h =>
  Real.rpow_le_rpow_of_exponent_le hr ((zpow_right_strictMono₀ (prime_one_lt p)).monotone h)

lemma shift_anti {r : ℝ} (hr : 0 < r) (h : r ≤ 1) : Antitone fun i => shift p i r := fun _ _ hi =>
  Real.rpow_le_rpow_of_exponent_ge hr h ((zpow_right_strictMono₀ (prime_one_lt p)).monotone hi)

lemma shift_inv (i : ℤ) {r : ℝ} (hr : 0 ≤ r) :
    shift p (-i) (shift p i r) = r := by
  rw [← shift_add _ _ _ hr, neg_add_cancel, shift_zero]

lemma shift_inv' (i : ℤ) {r : ℝ} (hr : 0 ≤ r) :
    shift p i (shift p (-i) r) = r := by
  rw [← shift_add _ _ _ hr, add_neg_cancel, shift_zero]

lemma shift_le_iff {i : ℤ} {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    shift p i r ≤ s ↔ r ≤ shift p (-i) s := by
  constructor
  · intro h
    rw [← shift_inv p i hr]
    exact shift_le p _ (shift_nonneg p _ hr) h
  · intro h
    rw [← shift_inv' p i hs]
    exact shift_le p _ hr h

end OAI.NumberTheory.Transcendence.FF.Split
