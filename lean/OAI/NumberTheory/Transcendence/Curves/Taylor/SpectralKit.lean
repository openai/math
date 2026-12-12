module

public import OAI.NumberTheory.Transcendence.Curves.Taylor.Spectral
public import OAI.NumberTheory.Transcendence.Curves.Taylor.Basic
public import OAI.NumberTheory.Transcendence.Curves.RCost.Split
public import OAI.NumberTheory.Transcendence.Deep.Gauss.Core
public import OAI.NumberTheory.Transcendence.Curves.RCost.TracePoly

/-!
# Spectral and window inequalities: local interface

Spectral norm = maximum modulus over sheets above a disk, omitting punctures.

`Cover.SpectralKit` for characteristic zero, complex and finite places:
* `.complex`, `.finite`: trace test, growth off disk.
* `.diskComplex`, `.diskFinite`: Cauchy estimates and short-window bounds.
* `.gauss`: to test spectral norm it suffices to consider a Gauss fiber.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Cover

variable {k : Type} [Field k] {L : Line k} (A : Cover L)
variable {Ω : Type} [NormedField Ω] (ι : k →+* Ω)

/-- Disk sup norm is definite on regular sections. Test it with coefficients
of power sums. On sections with controlled poles at infinity we have growth control too.
`traceLoss` is the degree at complex places and 1 at finite places. -/
structure SpectralBounds (traceLoss : ℝ) : Prop where
  posAt {x : A} (hx : x ∈ A.reg) (hne : x ≠ 0) (c : Ω) {r : ℝ} (hr : 0 < r) :
    0 < A.spectralAt ι c r x
  testAt {x : A} (hx : x ∈ A.reg) {c : Ω} {r : ℝ} (hr : 0 < r)
      {M : ℝ} (hM : 0 ≤ M) :
    A.spectralAt ι c r x ≤ M ↔
      ∀ m i : ℕ, ‖(Polynomial.taylor c
        ((A.tracePoly (x^m)).map ι)).coeff i‖ * r^i ≤ traceLoss * M^m
  growthAt {n : ℕ} {x : A} (hx : x ∈ A.W n)
      (c : Ω) {r : ℝ} (hr : 0 < r) (p : A.Pt ι) :
    ‖p x‖ ≤ A.spectralAt ι c r x * (max 1 (‖A.z p - c‖ / r)) ^ n

namespace SpectralBounds

variable {A ι} {loss : ℝ} (h : SpectralBounds A ι loss)
include h

theorem pos {x : A} (hx : x ∈ A.reg) (hne : x ≠ 0) :
    0 < A.spectral ι x :=
  h.posAt hx hne 0 zero_lt_one

theorem test {x : A} (hx : x ∈ A.reg) {M : ℝ} (hM : 0 ≤ M) :
    A.spectral ι x ≤ M ↔
      ∀ m i : ℕ, ‖ι ((A.tracePoly (x^m)).coeff i)‖ ≤ loss * M^m := by
  rw [spectral, h.testAt hx zero_lt_one hM]
  simp

theorem trace {x : A} (hx : x ∈ A.reg) (i : ℕ) :
    ‖ι ((A.tracePoly x).coeff i)‖ ≤ loss * A.spectral ι x := by
  simpa only [pow_one] using (h.test hx (spectral_nonneg ..)).mp le_rfl 1 i

theorem congr {Ω' : Type} [NormedField Ω'] {ι' : k →+* Ω'}
    (h' : SpectralBounds A ι' loss) (he : ∀ a, ‖ι a‖ = ‖ι' a‖)
    {x : A} (hx : x ∈ A.reg) :
    A.spectral ι x = A.spectral ι' x := by
  refine le_antisymm ((h.test hx (spectral_nonneg ..)).mpr ?_)
    ((h'.test hx (spectral_nonneg ..)).mpr ?_)
  · simp_rw [he]; exact (h'.test hx (spectral_nonneg ..)).mp le_rfl
  · simp_rw [← he]; exact (h.test hx (spectral_nonneg ..)).mp le_rfl

theorem growth {n : ℕ} {x : A} (hx : x ∈ A.W n) (p : A.Pt ι) :
    ‖p x‖ ≤ A.spectral ι x * (max 1 ‖A.z p‖) ^ n := by
  simpa [spectral] using h.growthAt hx 0 zero_lt_one p

/-- If a disk is contained in the dilation of another by s,
the norm there is at most s^n times the norm on the other for degree n. -/
theorem compare {n : ℕ} {x : A} (hx : x ∈ A.W n)
    {c c' : Ω} {r r' s : ℝ} (hr : 0 < r) (hs : 1 ≤ s)
    (hsub : ∀ z, ‖z - c'‖ ≤ r' → ‖z - c‖ ≤ s * r) :
    A.spectralAt ι c' r' x ≤ A.spectralAt ι c r x * s ^ n := by
  refine spectralAt_le (mul_nonneg (spectralAt_nonneg ..) (pow_nonneg (by linarith) _))
    fun p hp => (h.growthAt hx c hr p).trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (max_le hs ((div_le_iff₀ hr).mpr (hsub _ hp))) _) (spectralAt_nonneg ..)

theorem radial {n : ℕ} {x : A} (hx : x ∈ A.W n)
    (c : Ω) {r r' : ℝ} (hr : 0 < r) (hr' : r ≤ r') :
    A.spectralAt ι c r' x ≤ A.spectralAt ι c r x * (r'/r) ^ n := by
  refine h.compare hx hr ((one_le_div hr).mpr hr') ?_
  rw [div_mul_cancel₀ _ hr.ne']
  exact fun _ => id

end SpectralBounds

open PowerSeries

/-- Degree of a regular splitting cover, or the crude factorial bound. -/
def SplittingBudget (g : ℕ) : Prop :=
  (∃ T : Cover L, A.SplitBy T ∧ T.Regular ∧ T.deg = g) ∨ g = A.deg.factorial

theorem SplitBy.budget {A T : Cover L} (h : A.SplitBy T) (hT : T.Regular) :
    A.SplittingBudget T.deg :=
  Or.inl ⟨T,h,hT,rfl⟩

theorem SplittingBudget.ne_zero {A : Cover L} {g : ℕ} (h : A.SplittingBudget g) :
    g ≠ 0 := by
  rcases h with ⟨T,_,hT,rfl⟩|rfl
  · exact hT.2
  · exact Nat.factorial_ne_zero _

/-- Window comparisons, in an open disk of radius R not meeting the punctures.

Taylor coefficients at center have the Cauchy bound at radius S ≤ R.
For regular x the norm on an inner window (radius W ≤ S) is estimated by
just the jets through the pole degree n, with a loss depending on n.
-/
structure DiskBounds (c : Ω) (R S W : ℝ) (loss : ℕ → ℝ) : Prop where
  cauchy {x : A} {M : ℝ} (hM : 0 ≤ M)
      (h : ∀ p : A.Pt ι, ‖A.z p - c‖ < R → ‖p x‖ ≤ M)
      (p : A.Fiber ι c) (i : ℕ) :
    ‖coeff i (A.taylor p.1 x)‖ * S ^ i ≤ M
  coeff_le {x : A} (hx : x ∈ A.reg) (p : A.Fiber ι c) (i : ℕ) :
    ‖coeff i (A.taylor p.1 x)‖ * S ^ i ≤ A.spectralAt ι c S x
  window {n : ℕ} {x : A} (hx : x ∈ A.W n) {M : ℝ} (hM : 0 ≤ M)
      (h : ∀ (p : A.Fiber ι c) (i : ℕ), i ≤ n → ‖coeff i (A.taylor p.1 x)‖ * W ^ i ≤ M) :
    A.spectralAt ι c W x ≤ loss n * M

/-- Local estimates for the spectral norm. -/
class SpectralKit : Prop where
  complex {k : Type} [Field k] [CharZero k] {L : Line k}
      (A : Cover L) (ι : k →+* ℂ) :
    A.SpectralBounds ι A.deg
  finite {k : Type} [Field k] [CharZero k] {L : Line k}
      {Ω : Type} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω]
      (A : Cover L) (ι : k →+* Ω) :
    A.SpectralBounds ι 1
  gauss {k : Type} [Field k] [CharZero k] {L : Line k}
      {Ω : Type} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω]
      {A : Cover L} {ι : k →+* Ω} {z : Ω} (hz : IsGauss ι z)
      {x : A} (hx : x ∈ A.reg) {M : ℝ} (hM : 0 ≤ M) :
    A.spectral ι x ≤ M ↔ ∀ p : A.Fiber ι z, ‖p.1 x‖ ≤ M
  diskComplex {k : Type} [Field k] [CharZero k] {L : Line k}
      (A : Cover L) (ι : k →+* ℂ) {c : ℂ} {R : ℝ} (hR : 0 < R)
      (hd : ∀ z, ‖z - c‖ < R → L.d.eval₂ ι z ≠ 0) :
    A.DiskBounds ι c R R (R / 4) (fun n ↦ 2 * (n+1 : ℝ))
  diskFinite {k : Type} [Field k] [CharZero k] {L : Line k}
      {Ω : Type} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω]
      (A : Cover L) (ι : k →+* Ω) {g : ℕ} (hg : A.SplittingBudget g)
      {c : Ω} {R : ℝ} (hR : 0 < R) (hd : ∀ z, ‖z - c‖ < R → L.d.eval₂ ι z ≠ 0) :
    A.DiskBounds ι c R (R * ‖(g : Ω)‖ ^ 2) (R * ‖(g : Ω)‖ ^ 2) (fun _ ↦ 1)

end OAI.NumberTheory.Transcendence.Curves.Cover
