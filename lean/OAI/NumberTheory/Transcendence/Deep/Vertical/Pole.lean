module

public import OAI.NumberTheory.Transcendence.Deep.Vertical.Boundary

/-!
# Pole bounds, abstract framework

We package a pair of disc algebras over the probe family with a negative
jumps property. The intended algebras consist of families on probes
that extend as sections over the respective Riemann-Zariski discs.

In this setting we give `Disc.Pole` and a version `Disc.Growth`
also charging a degree at infinity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep.PX

open Polynomial

/-- Disc algebras, with lifting of regular scalars. -/
structure Disc (p : ℕ) [Fact p.Prime] (l : ℕ)
    (R : Type) [NormedCommRing R] [Algebra ℚ R] where
  θ : R →+* PX.C p
  nil (a) : θ a = 0 → a ^ l = 0
  left : Subalgebra ℚ (Probe p → R)
  right : Subalgebra ℚ (Probe p → R)
  x : Probe p → R
  y : Probe p → R
  mul : x * y = 1
  θ_x (σ) : θ (x σ) = Xc p
  x_left : x ∈ left
  y_right : y ∈ right
  lift_left (a : D) (ha : a ∈ RZ.regular Side.left.disc) :
    ∃ f ∈ left, ∀ σ : Probe p, θ (f σ) = σ a
  lift_right (a : D) (ha : a ∈ RZ.regular Side.right.disc) :
    ∃ f ∈ right, ∀ σ : Probe p, θ (f σ) = σ a

namespace Disc

variable {p : ℕ} [Fact p.Prime] {l : ℕ}
    {R : Type} [NormedCommRing R] [Algebra ℚ R] (Z : Disc p l R)

/-- Negative jumps property. -/
def Jump : Prop :=
  ∀ {s t : Probe p → R}, s ∈ Z.left → t ∈ Z.right →
    ∀ {B : ℝ}, (∀ σ, ‖Z.x σ * s σ - t σ‖ ≤ B) → ∀ σ, ‖t σ‖ ≤ B

def eval : ℚ[X] →ₐ[ℚ] (Probe p → R) := aeval Z.x

/-- Evaluate the same polynomial as a homogeneous form of degree its degree plus one,
on the inverse disc. -/
def rev (J : ℚ[X]) : Probe p → R := Z.y ^ (J.natDegree + 1) * Z.eval J

structure Growth (J : ℚ[X]) (b n : ℕ) (f : Probe p → R) : Prop where
  left : Z.eval J ^ b * f ∈ Z.left
  right : Z.rev J ^ b * (Z.y ^ n * f) ∈ Z.right

/-- Extension to both discs after allowing poles. -/
abbrev Pole (J : ℚ[X]) (b : ℕ) := Z.Growth J b 0

theorem pole_iff {J b f} : Z.Pole J b f ↔
    Z.eval J ^ b * f ∈ Z.left ∧ Z.rev J ^ b * f ∈ Z.right :=
  ⟨fun h ↦ ⟨h.left, by simpa using h.right⟩,
    fun h ↦ ⟨h.1, by simpa using h.2⟩⟩

variable (J : ℚ[X])

theorem yx : Z.y * Z.x = 1 := (mul_comm ..).trans Z.mul

theorem y_pow_eval : Z.y ^ J.natDegree * Z.eval J = aeval Z.y J.reverse := by
  let : Invertible Z.x := ⟨Z.y, Z.yx, Z.mul⟩
  have h : aeval Z.y J.reverse * Z.x ^ J.natDegree = Z.eval J :=
    eval₂_reverse_mul_pow (algebraMap _ _) Z.x J
  rw [← h, mul_left_comm, ← mul_pow, Z.yx, one_pow, mul_one]

theorem rev_eq : Z.rev J = Z.y * aeval Z.y J.reverse := by
  rw [rev, pow_succ', mul_assoc, y_pow_eval]

theorem eval_left : Z.eval J ∈ Z.left :=
  (Algebra.adjoin_le (Set.singleton_subset_iff.mpr Z.x_left)) (aeval_mem_adjoin_singleton _ _)

theorem aeval_right : aeval Z.y J ∈ Z.right :=
  (Algebra.adjoin_le (Set.singleton_subset_iff.mpr Z.y_right)) (aeval_mem_adjoin_singleton _ _)

theorem rev_right : Z.rev J ∈ Z.right := by
  rw [rev_eq]; exact Z.right.mul_mem Z.y_right (Z.aeval_right _)

theorem eval_apply (σ : Probe p) : Z.eval J σ = aeval (Z.x σ) J :=
  (aeval_algHom_apply (Pi.evalAlgHom ℚ (fun _ ↦ R) σ) Z.x J).symm

theorem rev_apply (σ : Probe p) : Z.rev J σ = Z.y σ * aeval (Z.y σ) J.reverse := by
  rw [rev_eq, Pi.mul_apply]
  exact congrArg _ (aeval_algHom_apply (Pi.evalAlgHom ℚ (fun _ ↦ R) σ) Z.y J.reverse).symm

variable {J Z} {b c n m : ℕ} {f g : Probe p → R}

theorem growth_of (hf : f ∈ Z.left) (hf' : f ∈ Z.right) : Z.Growth J b n f :=
  ⟨Z.left.mul_mem (Z.left.pow_mem (Z.eval_left _) _) hf,
    Z.right.mul_mem (Z.right.pow_mem (Z.rev_right _) _)
      (Z.right.mul_mem (Z.right.pow_mem Z.y_right _) hf')⟩

theorem Growth.zero : Z.Growth J b n 0 := growth_of Z.left.zero_mem Z.right.zero_mem

theorem Growth.one : Z.Growth J b n 1 := growth_of Z.left.one_mem Z.right.one_mem

theorem Growth.rat (a : ℚ) : Z.Growth J b n (fun _ ↦ algebraMap ℚ R a) :=
  growth_of (Z.left.algebraMap_mem a) (Z.right.algebraMap_mem a)

theorem Growth.add (hf : Z.Growth J b n f) (hg : Z.Growth J b n g) :
    Z.Growth J b n (f + g) :=
  ⟨by rw [mul_add]; exact Z.left.add_mem hf.left hg.left,
    by rw [mul_add, mul_add]; exact Z.right.add_mem hf.right hg.right⟩

theorem Growth.neg (hf : Z.Growth J b n f) : Z.Growth J b n (-f) :=
  ⟨by rw [mul_neg]; exact Z.left.neg_mem hf.left,
    by rw [mul_neg, mul_neg]; exact Z.right.neg_mem hf.right⟩

theorem Growth.sum {ι : Type*} {s : Finset ι} {t : ι → Probe p → R}
    (h : ∀ i ∈ s, Z.Growth J b n (t i)) : Z.Growth J b n (∑ i ∈ s, t i) :=
  Finset.sum_induction _ _ (fun _ _ ↦ Growth.add) Growth.zero h

theorem Growth.mul (hf : Z.Growth J b n f) (hg : Z.Growth J c m g) :
    Z.Growth J (b+c) (n+m) (f*g) := by
  constructor
  · rw [pow_add, mul_mul_mul_comm]
    exact Z.left.mul_mem hf.left hg.left
  · rw [pow_add, pow_add, mul_mul_mul_comm _ _ f g, mul_mul_mul_comm]
    exact Z.right.mul_mem hf.right hg.right

theorem Growth.mono (hf : Z.Growth J b n f) (hb : b ≤ c) (hn : n ≤ m) :
    Z.Growth J c m f := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [← mul_one f]
  exact hf.mul Growth.one

theorem Growth.pow (hf : Z.Growth J b n f) (k : ℕ) :
    Z.Growth J (k*b) (k*n) (f^k) := by
  induction k with
  | zero => rw [pow_zero]; exact Growth.one
  | succ k ih => rw [Nat.succ_mul, Nat.succ_mul, pow_succ]; exact ih.mul hf

theorem Pole.monotone (hf : Z.Pole J b f) (hb : b ≤ c) :
    Z.Pole J c f := hf.mono hb le_rfl

theorem Pole.prod {ι : Type*} {s : Finset ι} {t : ι → Probe p → R} {b : ι → ℕ}
    (h : ∀ i ∈ s, Z.Pole J (b i) (t i)) :
    Z.Pole J (∑ i ∈ s, b i) (∏ i ∈ s, t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact Growth.one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

theorem Growth.negative_right (hf : Z.Growth J b n f) {N : ℕ}
    (hN : (J.natDegree + 1) * b + n ≤ N) :
    Z.y ^ N * (Z.eval J ^ b * f) ∈ Z.right := by
  obtain ⟨N,rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [add_assoc, pow_add, pow_mul, mul_mul_mul_comm, ← mul_pow]
  exact (hf.mono le_rfl (Nat.le_add_right n N)).right

theorem blocks_aux [IsUltrametricDist R] (jump : Z.Jump)
    (hx : ∀ (σ : Probe p) (i : ℕ) (a : R), ‖Z.x σ ^ i * a‖ = ‖a‖)
    (N r : ℕ) (g : ℕ → Probe p → R)
    (hl : ∀ i < r, g i ∈ Z.left)
    (hr : ∀ i < r, Z.y ^ N * g i ∈ Z.right)
    {B : ℝ}
    (h : ∀ σ, ‖∑ i ∈ Finset.range r, (Z.x σ ^ (N+1))^i * g i σ‖ ≤ B) :
    ∀ i < r, ∀ σ, ‖g i σ‖ ≤ B := by
  induction r generalizing g with
  | zero => simp
  | succ r ih =>
    let s := ∑ i ∈ Finset.range r, (Z.x ^ (N+1))^i * g (i+1)
    let t := Z.y ^ N * g 0
    have hs : s ∈ Z.left := Z.left.sum_mem fun i hi ↦
      Z.left.mul_mem (Z.left.pow_mem (Z.left.pow_mem Z.x_left _) _)
        (hl _ (Nat.succ_lt_succ (Finset.mem_range.mp hi)))
    have ht : t ∈ Z.right := hr 0 (Nat.zero_lt_succ _)
    have ht' (σ : Probe p) : Z.x σ ^ N * t σ = g 0 σ := by
      have he : Z.x ^ N * t = g 0 := by
        unfold t
        rw [← mul_assoc, ← mul_pow, Z.mul, one_pow, one_mul]
      exact congrFun he σ
    have hm (σ) : ‖Z.x σ ^ (N+1) * s σ + g 0 σ‖ ≤ B := by
      simpa only [Finset.sum_range_succ', pow_succ', mul_assoc, pow_zero, one_mul,
        s, Finset.sum_apply, Pi.mul_apply, Pi.pow_apply, Finset.mul_sum] using h σ
    have h0 (σ) : ‖g 0 σ‖ ≤ B := by
      rw [← ht' σ, hx, ← norm_neg]
      refine jump hs (Z.right.neg_mem ht) (fun τ ↦ ?_) σ
      rw [Pi.neg_apply, sub_neg_eq_add, ← hx τ N, mul_add, ht' τ, ← mul_assoc, ← pow_succ]
      exact hm τ
    rintro (_|i) hi
    · exact h0
    · apply ih (fun j ↦ g (j+1)) (fun _ hj ↦ hl _ (Nat.succ_lt_succ hj))
        (fun _ hj ↦ hr _ (Nat.succ_lt_succ hj)) _ i (Nat.lt_of_succ_lt_succ hi)
      intro σ
      suffices ‖s σ‖ ≤ B by simpa [s]
      rw [← hx σ (N+1), ← add_sub_cancel_right (Z.x σ ^ _ * _) (g 0 σ)]
      rw [sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hm _) (by rw [norm_neg]; exact h0 _))

/-- Concatenation at stride N cannot decrease the maximum norm, provided N
strictly exceeds the degree (including losses to poles).
The hypotheses on the action of x and J express their Gauss scalar factors. -/
theorem blocks [IsUltrametricDist R] (jump : Z.Jump)
    (hx : ∀ (σ : Probe p) (i : ℕ) (a : R), ‖Z.x σ ^ i * a‖ = ‖a‖)
    {C : ℝ} (hC : 0 < C)
    (hJ : ∀ (σ : Probe p) (a : R), ‖Z.eval J σ ^ b * a‖ = C * ‖a‖)
    {N r : ℕ} (hN : (J.natDegree + 1) * b + n < N)
    (f : ℕ → Probe p → R) (hf : ∀ i < r, Z.Growth J b n (f i))
    {B : ℝ} (h : ∀ σ, ‖∑ i ∈ Finset.range r, (Z.x σ ^ N)^i * f i σ‖ ≤ B)
    (i : ℕ) (hi : i < r) (σ : Probe p) :
    ‖f i σ‖ ≤ B := by
  cases N with
  | zero => omega
  | succ N =>
    apply le_of_mul_le_mul_left _ hC
    rw [← hJ σ]
    refine blocks_aux jump hx N r (fun j ↦ Z.eval J ^ b * f j)
      (fun j hj ↦ (hf j hj).left)
      (fun j hj ↦ (hf j hj).negative_right (by omega)) (fun τ ↦ ?_) i hi σ
    simp_rw [Pi.mul_apply, Pi.pow_apply, mul_left_comm _ (Z.eval J τ ^ b),
      ← Finset.mul_sum, hJ]
    exact mul_le_mul_of_nonneg_left (h τ) hC.le

end Disc
end OAI.NumberTheory.Transcendence.Deep.PX
