module

public import OAI.NumberTheory.Transcendence.MumfordTate.L.StretchInterlace

/-!
# Frobenius stretching

Proof of the specification in `Stretch`. After interlacing
(`StretchInterlace`), we want to compare two long tapes differing
in their stations, using Frobenius gauges.

At each precision we clear denominators of gauges to work with
power series with controlled tails, then compose all Frobenius steps
with the appropriate variable expansions. We can go back through
the cleared gauge up to a power of X (cusp pole losses). So even at
the final endpoint of a tape it suffices to work at zero.

Truncate the resulting gauge to a polynomial; this lets us use our
generic tape bridge. Degree losses for `ℓ` steps are controlled
by a geometric series.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MumfordTate.L.Stretch
open Matrix MatrixApprox Compiler Real
open scoped Kronecker Polynomial PowerSeries

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ℂ_[p]

open PowerSeries

variable {a b c : ℝ} {d d' : ℕ}

section Series
variable {I J T : Type}
  {A : Matrix I J ℂ_[p]⟦X⟧} {B : Matrix J T ℂ_[p]⟦X⟧}

def Tail (d : ℕ) (a : ℝ) (A : Matrix I J K⟦X⟧) : Prop :=
  ∀ i j, ∀ n, d < n → ‖coeff n (A i j)‖ ≤ exp a

theorem Cost.mono (h : Cost a A) (hab : a ≤ b) : Cost b A :=
  fun i j n => (h i j n).trans (exp_le_exp.mpr hab)

theorem Cost.mul [Fintype J] (ha : Cost a A) (hb : Cost b B) : Cost (a+b) (A * B) := by
  intro i t n
  rw [Matrix.mul_apply, map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (exp_pos _).le fun j _ => ?_
  rw [coeff_mul]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (exp_pos _).le fun _ _ =>
    norm_mul_le_exp (ha _ _ _) (hb _ _ _)

theorem Cost.sub {A' : Matrix I J K⟦X⟧} (ha : Cost a A) (ha' : Cost a A') :
    Cost a (A - A') := by
  intro i j n
  rw [Matrix.sub_apply, map_sub]
  rw [sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ha _ _ _) ?_)
  rw [norm_neg]
  exact ha' _ _ _

theorem Cost.one [DecidableEq I] : Cost 0 (1 : Matrix I I K⟦X⟧) := by
  intro i j n
  rw [one_apply]
  split
  · rw [coeff_one]
    split <;> simp
  · simp

theorem Tail.one [DecidableEq I] : Tail 0 a (1 : Matrix I I K⟦X⟧) := by
  intro i j n hn
  rw [one_apply]
  split
  · rw [coeff_one, ite_eq_right hn.ne', norm_zero]
    positivity
  · rw [map_zero, norm_zero]; positivity

theorem Tail.mul [Fintype J] (ha : Cost a A) (hb : Cost b B)
    (hta : Tail d (a-c) A) (htb : Tail d' (b-c) B) :
    Tail (d + d') (a + b - c) (A * B) := by
  intro i t n hn
  rw [Matrix.mul_apply, map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (exp_pos _).le fun j _ => ?_
  rw [coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (exp_pos _).le fun u hu => ?_
  have : u.1 + u.2 = n := by simpa using hu
  by_cases h : d < u.1
  · rw [show a + b - c = a - c + b by ring]
    exact norm_mul_le_exp (hta _ _ _ h) (hb _ _ _)
  · rw [add_sub_assoc]
    exact norm_mul_le_exp (ha _ _ _) (htb _ _ _ (by omega))

theorem Tail.pull (h : Tail d a A) (ℓ : ℕ) :
    Tail (p ^ ℓ * d) a (pull ℓ A) := by
  intro i j n hn
  rw [Stretch.pull, Matrix.map_apply, coeff_expand]
  split
  · rename_i he
    refine h _ _ _ (lt_of_mul_lt_mul_left ?_ (Nat.zero_le (p ^ ℓ)))
    rwa [Nat.mul_div_cancel' he]
  · rw [norm_zero]; positivity

theorem map_tensorOne {R S : Type} [CommSemiring R] [CommSemiring S]
    [DecidableEq T] {F : Type} [FunLike F R S] [RingHomClass F R S]
    (A : Matrix I J R) (f : F) :
    (A ⊗ₖ (1 : Matrix T T R)).map f = A.map f ⊗ₖ 1 := by
  ext
  simp [one_apply, apply_ite f]

theorem map_scalarOne {R S : Type} [CommSemiring R] [CommSemiring S]
    [DecidableEq I] {F : Type} [FunLike F R S] [RingHomClass F R S]
    (c : R) (f : F) :
    (c • (1 : Matrix I I R)).map f = f c • (1 : Matrix I I S) := by
  ext
  simp [one_apply, apply_ite f]

end Series

variable {S M : ℕ → Type} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
  [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]

/-- Cleared gauge; precision charge c, cost a, budget d for the spill. -/
def Link (q d : ℕ) (c a : ℝ) (F G : Steps S M K⟦X⟧) : Prop :=
  ∃ (A : ∀ i, Matrix (S i) (S i) K⟦X⟧) (B : Matrix (S q) (S q) K⟦X⟧) (n : ℕ),
    n ≤ d ∧ (∀ i ≤ q, Cost a (A i)) ∧ Cost a B ∧ (∀ i ≤ q, Tail d (a-c) (A i)) ∧
    B * A q = (X ^ n : K⟦X⟧) • 1 ∧
    ∀ i < q, G i * (A i ⊗ₖ 1) = (A (i+1) ⊗ₖ 1) * F i

variable {q ℓ : ℕ}

section Link
variable {F G H : Steps S M ℂ_[p]⟦X⟧}

theorem Link.refl : Link q 0 c 0 F F :=
  ⟨fun _ => 1, 1, 0, le_rfl, fun _ _ => Cost.one, Cost.one, fun _ _ => Tail.one,
    by simp, fun _ _ => by simp⟩

theorem Link.trans (h : Link q d c a F G) (k : Link q d' c b G H) :
    Link q (d'+d) c (b+a) F H := by
  obtain ⟨A,B,n,hn,ha,hb,ht,hi,hw⟩ := h
  obtain ⟨R,C,m,hm,hr,hc,ht',hi',hw'⟩ := k
  refine ⟨fun i => R i * A i, B * C, m+n, Nat.add_le_add hm hn,
    fun i h => (hr i h).mul (ha i h), (hb.mul hc).mono (add_comm a b).le,
    fun i h => Tail.mul (hr i h) (ha i h) (ht' i h) (ht i h), ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc C, hi', Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, hi, smul_smul, pow_add]
  · intro i h
    rw [kronMulOne, kronMulOne, ← Matrix.mul_assoc, hw' i h, Matrix.mul_assoc, hw i h,
      Matrix.mul_assoc]

def stretch (ℓ : ℕ) (F : Steps S M K⟦X⟧) : Steps S M K⟦X⟧ := fun i => pull ℓ (F i)

section
omit [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
  [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]

theorem stretch_zero : stretch 0 F = F := by
  funext i
  ext j k : 1
  simp [stretch, pull]

theorem stretch_add (i j : ℕ) : stretch (i+j) F = stretch i (stretch j F) := by
  funext s
  ext r t : 1
  simp only [stretch, pull, Matrix.map_apply, pow_add]
  exact expand_mul ..

end

theorem Link.pull (h : Link q d c a F G) (ℓ : ℕ) :
    Link q (p ^ ℓ * d) c a (stretch ℓ F) (stretch ℓ G) := by
  obtain ⟨A,B,n,hn,ha,hb,ht,hi,hw⟩ := h
  refine ⟨fun i => Stretch.pull ℓ (A i), Stretch.pull ℓ B, p ^ ℓ * n,
    Nat.mul_le_mul_left _ hn, fun i h => (ha i h).pull _, hb.pull _,
    fun i h => (ht i h).pull _, ?_, ?_⟩
  · unfold Stretch.pull
    rw [← Matrix.map_mul, hi, map_scalarOne, map_pow, expand_X, pow_mul]
  · intro i h
    unfold stretch Stretch.pull
    rw [← map_tensorOne, ← Matrix.map_mul, hw i h, Matrix.map_mul, map_tensorOne]

end Link

open Filter

variable {ι : Type} {D : ℂ_[p][X]}

/-- Bookkeeping degree allowance. -/
def spill (D : K[X]) (ℓ j : ℕ) :=
  6 * (D.natDegree + 1) * (p ^ ℓ - 1) * j

theorem spill_succ (D : K[X]) (ℓ j : ℕ) :
    spill D (ℓ+1) j = spill D 1 j + p * spill D ℓ j := by
  unfold spill
  have hp := (Fact.out : p.Prime).pos
  have h : p ^ (ℓ+1) - 1 = (p ^ 1 - 1) + p * (p ^ ℓ - 1) := by
    rw [pow_succ', pow_one, Nat.mul_sub, mul_one]
    have : p ≤ p * p ^ ℓ := Nat.le_mul_of_pos_right _ (pow_pos hp _)
    omega
  rw [h]
  ring

theorem spill_covers (D : K[X]) {w j : ℕ} (hw : w ≤ j) :
    w + (D.natDegree + 1) * (w + 2 * p * j) ≤ spill D 1 j := by
  let d := D.natDegree + 1
  calc
    _ ≤ d * j + d * (j + 2 * p * j) := Nat.add_le_add
          (hw.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
          (Nat.mul_le_mul_left _ (Nat.add_le_add_right hw _))
    _ = d * ((2 + 2 * p) * j) := by ring
    _ ≤ d * ((6 * (p ^ 1 - 1)) * j) := by
      gcongr
      rw [pow_one]
      have := (Fact.out : p.Prime).two_le
      omega
    _ = _ := by unfold spill d; ring

section Clearing
open LaurentSeries Deep
local notation "Lr" => K⸨X⸩
local notation "inc" => HahnSeries.ofPowerSeries ℤ K

theorem gauss_inv {R : K⟦X⟧}
    (hd : ∀ i, ‖coeff i R‖ ≤ 1) (hd0 : ‖constantCoeff R‖ = 1) :
    GaussLE (inc R⁻¹) 1 := by
  apply GaussLE.ofPower
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rw [coeff_inv]
    split
    · simp [hd0]
    · rw [norm_mul, norm_neg, norm_inv, hd0, inv_one, one_mul]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => ?_
      split
      · rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hd _)).trans (ih _ ‹_›)
      · simp

def Controlled (D : K[X]) (w : ℕ) (f : Lr) :=
  HasOrder f (-w) ∧ Slope.Bound D f w (exp w)

theorem eventually_controlled {f : ι → Lr} (h : UniformSlope D f) :
    ∀ᶠ w in atTop, ∀ x, Controlled D w (f x) := by
  obtain ⟨n,c,b,h⟩ := h
  filter_upwards [eventually_ge_atTop (-n).toNat, eventually_ge_atTop c,
    (Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop b)] with w hw hc hb x
  exact ⟨(h x).1.mono (by omega), (h x).2.mono hc hb⟩

variable {w j : ℕ} {R : ℂ_[p]⟦X⟧} {I : Type} {U : Matrix I I ℂ_[p]⸨X⸩}

def factorLS (w : ℕ) (R : K⟦X⟧) : Lr :=
  HahnSeries.single (w:ℤ) (1:K) * inc R

theorem factor_gauss (hr : GaussLE (inc R) 1) :
    GaussLE (factorLS w R) 1 := by
  unfold factorLS
  simpa using (GaussLE.single (w:ℤ) (norm_one (α := K)).le).mul hr

def cleared (w : ℕ) (R : K⟦X⟧) (U : Matrix I I Lr) :=
  (factorLS w R • U).map regularPart

theorem cleared_map (hu : ∀ i k, Controlled D w (U i k)) :
    (cleared w R U).map inc = factorLS w R • U := by
  ext i k : 1
  rw [Matrix.map_apply, cleared, Matrix.map_apply]
  refine HasOrder.coe_regularPart ?_
  have hz := ((hasOrder_single w (1:K)).mul (hasOrder_coe R)).mul (hu i k).1
  rw [add_zero, add_neg_cancel] at hz
  exact hz

theorem cleared_cost (hu : ∀ i k, Controlled D w (U i k)) (hr : GaussLE (inc R) 1) :
    Cost w (cleared w R U) := by
  intro i k n
  rw [cleared, Matrix.map_apply, coeff_regularPart]
  have h := (factor_gauss (w := w) hr).mul (hu i k).2.bounded
  rw [one_mul] at h
  exact h n

theorem cleared_tail (hu : ∀ i k, Controlled D w (U i k)) (hj : w ≤ j)
    (he : R = (D : K⟦X⟧) ^ (w + 2 * p * j)) (hr : GaussLE (inc R) 1) :
    Tail (spill D 1 j) (w - log p * j) (cleared w R U) := by
  intro i k n hn
  obtain ⟨x,hx,herr⟩ := (hu i k).2.approx j
  have h := ((factor_gauss (w := w) hr).mul herr) n
  have hz : (factorLS w R * x).coeff n = 0 := by
    rw [factorLS, mul_assoc, he, map_pow]
    apply (DegreeLE.single w (1:K)).mul hx
    exact_mod_cast (spill_covers D hj).trans_lt hn
  rw [one_mul, mul_sub, HahnSeries.coeff_sub, hz, sub_zero, ← expLoss, zero_sub,
    ← exp_add, ← sub_eq_add_neg] at h
  rw [cleared, Matrix.map_apply, coeff_regularPart]
  exact h

theorem factor_inverse {R' : K⟦X⟧} (h : R' * R = 1) :
    factorLS w R' * factorLS w R = inc (X ^ (w+w)) := by
  rw [factorLS, factorLS, mul_mul_mul_comm, ← map_mul (inc), h, map_one (inc), mul_one,
    map_pow, PowerSeries.coe_X]
  simp

private theorem cancelScale {T : Type} [CommRing T] [Fintype I] [DecidableEq I]
    (g : GL I T) {s t u : T} (h : s * t = u) :
    s • g⁻¹.val * t • g.val = u • (1 : Matrix I I T) := by
  rw [Matrix.smul_mul, Matrix.mul_smul, Units.inv_mul, smul_smul, h]

private theorem scaleMove {I J T : Type} [CommRing T] [Fintype I] [Fintype J]
    {X Y : Matrix J I T} {A : Matrix I I T} {B : Matrix J J T}
    (t : T) (h : X * A = B * Y) :
    X * t • A = t • B * Y := by
  rw [Matrix.mul_smul, Matrix.smul_mul, h]

/-- Clear a one-step family uniformly. -/
theorem link_one (hd : ∀ n, ‖D.coeff n‖ ≤ 1) (hd0 : ‖D.coeff 0‖ = 1)
    {F G : ι → Steps S M K⟦X⟧} (h : StretchGauge q D F G) :
    ∃ a : ℝ, ∀ᶠ j in atTop, ∀ x,
      Link q (spill D 1 j) (log p * j) a (stretch 1 (F x)) (G x) := by
  obtain ⟨J,hJ⟩ := h
  have hf : ∀ᶠ w in atTop, ∀ i ≤ q, ∀ s t x, Controlled D w ((J x i).val s t) :=
    (eventually_all_finite (Set.finite_Iic q)).mpr fun i hi =>
      eventually_all.mpr fun s => eventually_all.mpr fun t =>
        eventually_controlled (hJ.slope i hi s t)
  have hi : ∀ᶠ w in atTop, ∀ s t x, Controlled D w ((J x q)⁻¹.val s t) :=
    eventually_all.mpr fun s => eventually_all.mpr fun t =>
      eventually_controlled (hJ.slope_inv q le_rfl s t)
  obtain ⟨w,hf,hi⟩ := (hf.and hi).exists
  refine ⟨w, ?_⟩
  filter_upwards [eventually_ge_atTop w] with j hj x
  let E : K⟦X⟧ := D
  have hd' (i) : ‖coeff i E‖ ≤ 1 := by simpa [E] using hd i
  have hd0' : ‖constantCoeff E‖ = 1 := by
    simpa [E] using hd0
  let R := E ^ (w + 2 * p * j)
  let R' := E⁻¹ ^ (w + 2 * p * j)
  have hr : GaussLE (inc R) 1 := by
    simpa only [R, map_pow, one_pow] using (GaussLE.ofPower hd').pow (w + 2 * p * j)
  have hr' : GaussLE (inc R') 1 := by
    simpa only [R', map_pow, one_pow] using (gauss_inv hd' hd0').pow (w + 2 * p * j)
  have hrr : R' * R = 1 := by
    rw [mul_comm, ← mul_pow, PowerSeries.mul_inv_cancel _ (by
      apply norm_ne_zero_iff.mp; rw [hd0']; exact one_ne_zero), one_pow]
  have hu := fun i h s t => hf i h s t x
  have hv := fun s t => hi s t x
  refine ⟨fun i => cleared w R (J x i).val, cleared w R' (J x q)⁻¹.val, w+w,
    ?_, fun i h => cleared_cost (hu i h) hr, cleared_cost hv hr',
    fun i h => cleared_tail (hu i h) hj rfl hr, ?_, ?_⟩
  · exact (Nat.add_le_add_left ((Nat.le_add_right ..).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))) _).trans (spill_covers D hj)
  · apply Matrix.map_injective (HahnSeries.ofPowerSeries_injective (Γ := ℤ))
    dsimp only
    rw [Matrix.map_mul, cleared_map hv, cleared_map (hu _ le_rfl), map_scalarOne]
    exact cancelScale _ (factor_inverse hrr)
  · intro i h
    have e : (stretch 1 (F x) i).map inc =
        (F x i).map (fun f =>
          LaurentSeries.expand ⟨p, (Fact.out : p.Prime).pos⟩ (inc f)) := by
      ext _ _ : 1
      simp only [stretch, pull, Matrix.map_apply, pow_one]
      exact (LaurentSeries.expand_coe ⟨p, (Fact.out : p.Prime).pos⟩ _).symm
    apply Matrix.map_injective (HahnSeries.ofPowerSeries_injective (Γ := ℤ))
    dsimp only
    rw [Matrix.map_mul, Matrix.map_mul, e, map_tensorOne, map_tensorOne,
      cleared_map (hu _ h.le), cleared_map (hu _ h),
      smul_kronecker, smul_kronecker]
    exact scaleMove _ (hJ.intertwine x i h)

end Clearing

theorem link_steps (hd : ∀ n, ‖D.coeff n‖ ≤ 1) (hd0 : ‖D.coeff 0‖ = 1)
    {F : ℕ → ι → Steps S M K⟦X⟧} (hg : ∀ k < ℓ, StretchGauge q D (F k) (F (k + 1))) :
    ∃ a : ℝ, ∀ᶠ j in atTop, ∀ x,
      Link q (spill D ℓ j) (log p * j) a (stretch ℓ (F 0 x)) (F ℓ x) := by
  induction ℓ with
  | zero =>
    refine ⟨0, Eventually.of_forall fun j x => ?_⟩
    rw [stretch_zero, show spill D 0 j = 0 by simp [spill]]
    exact Link.refl
  | succ ℓ ih =>
    obtain ⟨a,ha⟩ := ih (fun i h => hg i (by omega))
    obtain ⟨b,hb⟩ := link_one hd hd0 (hg ℓ (by omega))
    refine ⟨b+a, ?_⟩
    filter_upwards [ha,hb] with j ha hb x
    have h := ((ha x).pull 1).trans (hb x)
    rw [← stretch_add, add_comm 1 ℓ, pow_one, ← spill_succ] at h
    exact h

/-! ## Running the tapes -/
section Return
variable {I : Type}

theorem crop [Fintype I] [DecidableEq I] (m : ℕ)
    {A B : Matrix I I K⟦X⟧} (hb : Cost a B)
    {n : ℕ} (h : B * A = (X ^ n : K⟦X⟧) • 1) :
    ∃ C, Paid a C ∧ LowRank (n * Fintype.card I)
      (C * conv m m A - (1 : Matrix (Fin m × I) (Fin m × I) K)) := by
  let jump (i : Fin m) := if h : i.val + n < m then (⟨_,h⟩ : Fin m) else i
  refine ⟨_, (hb.conv m m).submatrix (Prod.map jump id) Function.injective_id,
    LowRank.high_rows ?_⟩
  rintro ⟨i,u⟩ ⟨j,v⟩ (hk : i.val + n < m)
  rw [Matrix.sub_apply, one_apply]
  change (conv m m B * conv m m A) (jump i, u) (j,v) - _ = 0
  rw [conv_mul_conv le_rfl, h, sub_eq_zero]
  by_cases huv : u = v
  · simp [conv, jump, hk, one_apply, huv, coeff_X_pow, Fin.ext_iff]
    have : (⟨_,hk⟩ : Fin m).val = i.val + n := rfl
    split_ifs <;> first | rfl | omega
  · simp [conv, one_apply, huv]

end Return

section Trunc
variable {I J : Type}
  {A B : Matrix I I ℂ_[p]⟦X⟧}

def clip (d : ℕ) (A : Matrix I I K⟦X⟧) : Matrix I I K[X] :=
  A.map (trunc (d+1))

theorem clip_degree (i j : I) : (clip d A i j).natDegree ≤ d :=
  Nat.le_of_lt_succ (natDegree_trunc_lt _ _)

theorem Tail.clip (h : Tail d a A) : Cost a (asSeries (clip d A) - A) := by
  intro i j n
  rw [Matrix.sub_apply, map_sub, asSeries_apply, Polynomial.coeff_coe, Stretch.clip,
    Matrix.map_apply, coeff_trunc]
  split
  · rw [sub_self, norm_zero]; positivity
  · rw [zero_sub, norm_neg]
    exact h i j n (by omega)

theorem Cost.tensorOne [DecidableEq J] (h : Cost a (B - A)) :
    Cost a (B ⊗ₖ (1 : Matrix J J K⟦X⟧) - A ⊗ₖ 1) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ n
  by_cases huv : u = v
  · simpa [one_apply, huv] using h i j n
  · simp [one_apply, huv, (exp_pos _).le]

theorem Cost.pert_conv [Fintype I] [Fintype J] (m n : ℕ)
    {P Q : Matrix I J K⟦X⟧} (h : Cost a (P - Q)) :
    Pert 0 a (L.conv m n P) (L.conv m n Q) :=
  Pert.pay (by
    change Paid a (convLinear m n P - convLinear m n Q)
    rw [← map_sub]; exact h.conv m n)

end Trunc

theorem Link.gate {F G : Steps S M K⟦X⟧} (h : Link q d c b F G)
    {B : ℝ} (hb : Cap S M q B)
    (t : Tape K) (m : ℕ) (ht : ∀ i < q, ∀ j < t.depth, ‖t.center i j‖ ≤ 1)
    (hba : b ≤ a) (ha : 0 ≤ a)
    (hf : ∀ i < q, Cost a (F i)) (hg : ∀ i < q, Cost a (G i)) :
    ∃ L R, Pert (q * ((1 + 2*t.depth) * d * B) + d*B) (a * (q + 3) - c)
      (t.gate m q F) (warp L R (t.gate m q G)) := by
  obtain ⟨A,D,n,hn,_,hd,htail,hi,hw⟩ := h
  obtain ⟨C,hc,hl⟩ := crop m (hd.mono hba) hi
  let P := fun i => clip d (A i)
  refine ⟨C, conv m m (asSeries (P 0)), ?_⟩
  rw [warp_eq_kron]
  refine (t.pert_bridge hb (fun i h => (paid_shifts m (ht i h)).mono ha)
    (fun i h => (hf i h).sandwich _ (ht i h)) (fun i h => (hg i h).sandwich _ (ht i h))
    P (fun _ _ => clip_degree) (d := d) (r := 0) (e := a+(b-c)) ?_
    ha (Nat.cast_nonneg d) hc ?_).mono (by simp) ?_
  · intro i h
    apply Cost.pert_conv
    have h₀ := ((hg i h).mul (htail i h.le).clip.tensorOne).sub
      (((htail (i+1) h).clip.tensorOne.mul (hf i h)).mono (add_comm _ _).le)
    rw [Matrix.mul_sub, Matrix.sub_mul, hw i h, sub_sub_sub_cancel_right] at h₀
    exact h₀
  · refine ((((htail _ le_rfl).clip.pert_conv m m).left hc).trans_low hl).mono ?_ le_rfl
    rw [zero_add]; gcongr
  · rw [fee_free]
    linarith only [hba]

/-! ## Conclusion -/

omit [∀ i, DecidableEq (S i)] [∀ i, DecidableEq (M i)] in
theorem eventually_cost {F : ι → Steps S M K⟦X⟧}
    (h : ∀ i < q, ∀ r s, ∃ C, ∀ x n,
      ‖coeff n (F x i r s)‖ ≤ C) :
    ∀ᶠ a in atTop, ∀ x, ∀ i < q, Cost a (F x i) := by
  have e : ∀ᶠ a in atTop, ∀ i < q, ∀ r s x n, ‖coeff n (F x i r s)‖ ≤ exp a := by
    refine (eventually_all_finite (Set.finite_Iio q)).mpr fun i hi =>
      eventually_all.mpr fun r => eventually_all.mpr fun s => ?_
    obtain ⟨C,hC⟩ := h i hi r s
    filter_upwards [tendsto_exp_atTop.eventually (eventually_ge_atTop C)] with a ha x n
    exact (hC x n).trans ha
  filter_upwards [e] with a ha x i hi r s n
  exact ha i hi r s x n

private theorem budget (D : K[X]) (q ℓ j t m : ℕ) {δ B : ℝ}
    (hB : 0 ≤ B) (hj : j ≤ δ * (m:ℝ)) :
    q * (t * (p ^ ℓ * j) * B) +
      (q * ((1 + 2*t) * spill D ℓ j * B) + spill D ℓ j * B)
    ≤ 16 * (t + 1) * (q + 1) * (D.natDegree + 1) * δ * p ^ ℓ * m * B := by
  let E := ((D.natDegree:ℝ) + 1) * (p ^ ℓ * (j:ℝ))
  have h₁ : p ^ ℓ * (j:ℝ) ≤ E :=
    le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left (by positivity))
  have h₂ : (spill D ℓ j : ℝ) ≤ 6 * E := by
    unfold spill E
    rw [← mul_assoc (_ + 1) _ (j:ℝ), ← mul_assoc 6, ← mul_assoc 6]
    push_cast
    have : ((p ^ ℓ - 1 : ℕ) : ℝ) ≤ (p:ℝ) ^ ℓ := by exact_mod_cast Nat.sub_le (p ^ ℓ) 1
    gcongr
  calc
    _ ≤ q * (t * E * B) + (q * ((1 + 2*t) * (6*E) * B) + (6*E)*B) := by gcongr
    _ ≤ 16 * (t+1) * (q+1) * E * B := by
      rw [← sub_nonneg]
      ring_nf
      positivity
    _ ≤ 16 * (t+1) * (q+1) * ((D.natDegree + 1) * (p ^ ℓ * (δ * m))) * B := by
      unfold E; gcongr
    _ = _ := by ring

theorem assemblyStep : StretchTheorem where
  run {p} hp {ι S M} _ _ _ _ q ℓ D F hd hd0 hb hg B hB δ hδ := by
    obtain ⟨b,hlink⟩ := link_steps hd hd0 hg
    obtain ⟨a,hba,ha,hf,hg'⟩ := ((eventually_ge_atTop b).and ((eventually_ge_atTop 0).and
      ((eventually_cost (hb 0 (Nat.zero_le _))).and (eventually_cost (hb ℓ le_rfl))))).exists
    have logpos : 0 < log p := pLog_pos
    have ht : Tendsto (fun m : ℕ => δ * (m:ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop hδ tendsto_natCast_atTop_atTop
    filter_upwards [(tendsto_nat_floor_atTop.comp ht).eventually hlink,
      (ht.const_mul_atTop logpos).eventually (eventually_ge_atTop (2 * (a * (q+3) + log p)))]
      with m hl hm x t u pair
    simp only [Function.comp_apply] at hl
    have gate := (hl x).gate hB u (p ^ ℓ * m) (by rw [← pair.depth]; exact pair.new)
      hba ha (fun i hi => (hf x i hi).pull ℓ) (hg' x)
    rw [← pair.depth] at gate
    obtain ⟨L,R,h⟩ := gates_stack (m := m) pair rfl ⌊δ * m⌋₊ hB (hf x)
      (by linarith only [ha]) gate
    refine ⟨L,R,h.mono (budget D _ _ _ _ _
      ((Nat.cast_nonneg _).trans (hB q le_rfl)) (Nat.floor_le (by positivity))) ?_⟩
    linarith only [hm, mul_lt_mul_of_pos_left (Nat.lt_floor_add_one (δ * m)) logpos]

end OAI.NumberTheory.Transcendence.MumfordTate.L.Stretch
