module

public import OAI.NumberTheory.Langlands.Period.Classic.Integral
public import OAI.ArithmeticGeometry.Langlands.FF.WittTheta

/-!
# Embedding A_cris into the FF ring

We model the p-adic completion of the explicit integral crystalline ring
inside W = B(tail 1). We prove:

* Every p-adic Cauchy sequence (standard normalization) has a limit.
* Limit zero iff sequence is p-adically null. For this direction we prove
  the pre-completion integral ring is closed *relative to Ainf[1/p]*,
  by controlling each digit.
* These limits form a subring A_cris.

Thus A_cris here literally represents the Cauchy-sequence completion
(no further quotient).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Period.Classic

open _root_.OAI.NumberTheory.Langlands.Witt ArithmeticGeometry.Langlands.FF Filter Topology

variable {p : ℕ} [Fact p.Prime]

def scale (p : ℕ) [Fact p.Prime] (n : ℕ) : ℚ_[p] := ((p : ℚ_[p]) ^ n)⁻¹

/-- Representatives in the p-adic completion. -/
structure Cauchy (y : ℕ → Q p) : Prop where
  bound : ∀ n, Bound (y n)
  diff : ∀ n m : ℕ, n ≤ m → Bound (scale p n • (y m - y n))

/-- Represents zero, i.e. n-th term is in p^n times the integral ring. -/
def Null (y : ℕ → Q p) : Prop :=
  ∀ n, Bound (scale p n • y n)

namespace Cauchy

variable {x y : ℕ → Q p}

lemma add (hx : Cauchy x) (hy : Cauchy y) : Cauchy fun n => x n + y n where
  bound n := (hx.bound n).add (hy.bound n)
  diff n m h := by
    rw [add_sub_add_comm, smul_add]
    exact (hx.diff n m h).add (hy.diff n m h)

lemma neg (hx : Cauchy x) : Cauchy fun n => -x n where
  bound n := (integral p).neg_mem (hx.bound n)
  diff n m h := by
    rw [neg_sub_neg, ← neg_sub, smul_neg]
    exact (integral p).neg_mem (hx.diff n m h)

lemma mul (hx : Cauchy x) (hy : Cauchy y) : Cauchy fun n => x n * y n where
  bound n := (hx.bound n).mul (hy.bound n)
  diff n m h := by
    rw [show x m * y m - x n * y n = (x m - x n) * y m + x n * (y m - y n) by ring,
      smul_add, ← smul_mul_assoc, ← mul_smul_comm]
    exact ((hx.diff n m h).mul (hy.bound m)).add ((hx.bound n).mul (hy.diff n m h))

lemma const {z : Q p} (h : Bound z) : Cauchy fun _ => z where
  bound _ := h
  diff _ _ _ := by rw [sub_self, smul_zero]; exact (integral p).zero_mem

end Cauchy

abbrev tail : Region := .plusTail 1 one_pos

variable [Theory] [WittData]

abbrev W (p : ℕ) [Fact p.Prime] := Bt p (Cp p) tail

def incl (p : ℕ) [Fact p.Prime] : Q p →ₐ[ℚ_[p]] W p :=
  B.ofLaurent ..

lemma incl_injective (p : ℕ) [Fact p.Prime] : Function.Injective (incl p) :=
  B.ofLaurent_injective

lemma norm_incl_le (x : Q p) (r : ℝ) :
    ‖incl p x‖ ≤ r ↔ ∀ i : ℤ, (p : ℝ)^(-i) * ‖x.digit i‖ ≤ r := by
  rw [incl, B.norm_plusTail, B.gauss_ofLaurent_le_iff (show (1:ℝ) ∈ tail from le_refl (1:ℝ))]
  simp only [Real.rpow_one]

lemma Bound.norm {x : Q p} (hx : Bound x) : ‖incl p x‖ ≤ 1 :=
  (norm_incl_le ..).mpr fun i => (hx i).weight p

lemma scaled {x : Q p} {n : ℕ} (hx : Bound (scale p n • x)) :
    ‖incl p x‖ ≤ (p : ℝ)⁻¹ ^ n := by
  have h := hx.norm
  rw [map_smul, norm_smul, scale, norm_inv, norm_pow, Padic.norm_p] at h
  exact (inv_mul_le_one₀ (pow_pos (inv_pos.mpr (pos p)) _)).mp h

omit [Theory] [WittData] in
lemma decay (p : ℕ) [Fact p.Prime] :
    Tendsto (fun n : ℕ => (p : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one
    (inv_pos.mpr (pos p)).le (inv_lt_one_of_one_lt₀ (gtOne p))

lemma Cauchy.exists_limit {x : ℕ → Q p} (hx : Cauchy x) :
    ∃ z, Tendsto (fun n => incl p (x n)) atTop (𝓝 z) := by
  apply cauchySeq_tendsto_of_complete
  refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
  obtain ⟨N, hN⟩ := ((decay p).eventually (gt_mem_nhds hε)).exists
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm, ← map_sub]
  exact (scaled (hx.diff N n hn)).trans_lt hN

lemma closed {x : ℕ → Q p} (hx : ∀ᶠ n in atTop, Bound (x n))
    {z : Q p} (hz : Tendsto (fun n => incl p (x n)) atTop (𝓝 (incl p z))) :
    Bound z := by
  intro i
  obtain ⟨r, hr, h⟩ := Good.exists_pos p i
  obtain ⟨n, hxn, hn⟩ := (hx.and (hz.eventually (Metric.ball_mem_nhds _
    (mul_pos (zpow_pos (pos p) (-i)) hr)))).exists
  rw [dist_comm, dist_eq_norm, ← map_sub] at hn
  rw [← sub_add_cancel z (x n)]
  obtain ⟨j, hji, hj⟩ := Laurent.exists_digit_add_le (z-x n) (x n) i
  rcases le_max_iff.mp hj with h' | h'
  · refine h.mono le_rfl (h'.trans ?_)
    refine le_of_mul_le_mul_left ?_ (zpow_pos (pos p) (-j))
    exact ((norm_incl_le ..).mp hn.le j).trans (mul_le_mul_of_nonneg_right
      (zpow_le_zpow_right₀ (gtOne p).le (neg_le_neg hji)) hr.le)
  · exact (hxn j).mono hji h'

lemma Cauchy.zero_iff {x : ℕ → Q p} (hx : Cauchy x) :
    Tendsto (fun n => incl p (x n)) atTop (𝓝 0) ↔ Null x := by
  constructor
  · intro h n
    apply closed (x := fun m => -(scale p n • (x m - x n)))
    · exact (eventually_ge_atTop n).mono fun m hm => (integral p).neg_mem (hx.diff n m hm)
    · simpa only [map_neg, map_smul, map_sub, zero_sub, smul_neg, neg_neg] using
        (((h.sub tendsto_const_nhds (b := incl p (x n))).const_smul (scale p n)).neg)
  · intro h
    exact squeeze_zero_norm (fun n => scaled (h n)) (decay p)

/-- Classically completed integral crystalline ring. -/
def Acris (p : ℕ) [Fact p.Prime] : Subring (W p) where
  carrier := {z | ∃ x : ℕ → Q p, Cauchy x ∧
    Tendsto (fun n => incl p (x n)) atTop (𝓝 z)}
  add_mem' := by
    rintro _ _ ⟨x,hx,hx'⟩ ⟨y,hy,hy'⟩
    exact ⟨_, hx.add hy, by simpa only [map_add] using hx'.add hy'⟩
  mul_mem' := by
    rintro _ _ ⟨x,hx,hx'⟩ ⟨y,hy,hy'⟩
    exact ⟨_, hx.mul hy, by simpa only [map_mul] using hx'.mul hy'⟩
  neg_mem' := by
    rintro _ ⟨x,hx,hx'⟩
    exact ⟨_, hx.neg, by simpa only [map_neg] using hx'.neg⟩
  zero_mem' := ⟨_, .const (integral p).zero_mem, by simpa only [map_zero] using tendsto_const_nhds⟩
  one_mem' := ⟨_, .const (integral p).one_mem, by simpa only [map_one] using tendsto_const_nhds⟩

lemma Bound.incl_mem {x : Q p} (hx : Bound x) : incl p x ∈ Acris p :=
  ⟨_, .const hx, tendsto_const_nhds⟩

lemma Acris_map (f : Q p →ₐ[ℚ_[p]] Q p) (hf : ∀ x, Bound x → Bound (f x))
    (g : W p →ₐ[ℚ_[p]] W p) (hg : Continuous g)
    (he : ∀ x, incl p (f x) = g (incl p x))
    {z : W p} (hz : z ∈ Acris p) :
    g z ∈ Acris p := by
  obtain ⟨x,hx,hx'⟩ := hz
  refine ⟨fun n => f (x n), ⟨fun n => hf _ (hx.bound _), fun n m h => ?_⟩, ?_⟩
  · rw [← map_sub, ← map_smul]
    exact hf _ (hx.diff n m h)
  · simpa only [he, Function.comp_def] using (hg.tendsto z).comp hx'

/-- Bcris+, obtained by adjoining ℚp (i.e. inverting p). -/
def plus (p : ℕ) [Fact p.Prime] : Subalgebra ℚ_[p] (W p) :=
  Algebra.adjoin _ (Acris p : Set (W p))

lemma plus_of_mem {x : W p} (hx : x ∈ Acris p) : x ∈ plus p :=
  Algebra.subset_adjoin hx

lemma plus_map
    (g : W p →ₐ[ℚ_[p]] W p)
    (h : ∀ x ∈ Acris p, g x ∈ Acris p) :
    plus p ≤ (plus p).comap g :=
  Algebra.adjoin_le fun x hx => plus_of_mem (h x hx)

end OAI.NumberTheory.Langlands.Period.Classic
