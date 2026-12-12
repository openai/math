module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Module

/-!
# A quadratic calculation with ASD congruences

Work with sequences of complexes up to a notion of p-adic boundedness.
No extension of absolute value is needed. After a choice of embedding ℚp → ℂ,
our notion of bounded sequences is the complex span of the sequences valued in ℤp.
Lag gives an operator on sequences modulo bounded ones.

Suppose one has a sequence with known degree-two Euler denominator,
satisfying an unknown degree-two Euler relation modulo bounded sequences,
and dually, with the **reciprocal** unknown denominator for the reciprocal data.
We show the denominators match. The reason: bounded errors can't hide any
discrepancy in *both* reciprocal places.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.CForms.Detector

open Submodule

scoped instance detectorPrime (p : Nat.Primes) : Fact (Nat.Prime p) := ⟨p.2⟩

variable {p : Nat.Primes} (ι : ℚ_[p] →+* ℂ)

def bounded : Submodule ℂ (ℕ → ℂ) :=
  span ℂ (Set.range fun f : ℕ → ℤ_[p] => fun n => ι (f n))

abbrev Tracks : Type := (ℕ → ℂ) ⧸ bounded ι

def track : (ℕ → ℂ) →ₗ[ℂ] Tracks ι := (bounded ι).mkQ

lemma track_eq_zero (f : ℕ → ℂ) : track ι f = 0 ↔ f ∈ bounded ι :=
  Submodule.Quotient.mk_eq_zero _

lemma integral_bounded (f : ℕ → ℤ_[p]) : (fun n => ι (f n)) ∈ bounded ι :=
  subset_span ⟨f, rfl⟩

lemma mul_bounded {f g : ℕ → ℂ} (hf : f ∈ bounded ι) (hg : g ∈ bounded ι) :
    f * g ∈ bounded ι := by
  induction hf, hg using span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨x, rfl⟩ := hx
    obtain ⟨y, rfl⟩ := hy
    convert integral_bounded ι (x*y) using 1
    ext
    simp
  | zero_left | zero_right => simp
  | add_left _ _ _ _ _ _ h h' => rw [add_mul]; exact add_mem h h'
  | add_right _ _ _ _ _ _ h h' => rw [mul_add]; exact add_mem h h'
  | smul_left _ _ _ _ _ h => rw [smul_mul_assoc]; exact smul_mem _ _ h
  | smul_right _ _ _ _ _ h => rw [mul_smul_comm]; exact smul_mem _ _ h

lemma track_congr_succ {f g : ℕ → ℂ} (h : ∀ n, f (n+1) = g (n+1)) :
    track ι f = track ι g := by
  rw [← sub_eq_zero, ← map_sub, track_eq_zero]
  convert (bounded ι).smul_mem (f 0 - g 0)
    (integral_bounded ι fun n => if n=0 then 1 else 0) using 1
  funext n
  cases n <;> simp [h]

/-- Shift sequences right by one (insert zero). -/
def lagRaw : (ℕ → ℂ) →ₗ[ℂ] (ℕ → ℂ) where
  toFun f
    | 0 => 0
    | n+1 => f n
  map_add' _ _ := by funext n; cases n <;> simp
  map_smul' _ _ := by funext n; cases n <;> simp

def lag : Tracks ι →ₗ[ℂ] Tracks ι :=
  (bounded ι).mapQ _ lagRaw (by
    rw [bounded, span_le]
    rintro _ ⟨f, rfl⟩
    change lagRaw _ ∈ bounded ι
    convert integral_bounded ι (fun n => if n=0 then 0 else f (n-1)) using 1
    funext n
    cases n <;> simp [lagRaw])

lemma lag_track (f : ℕ → ℂ) : lag ι (track ι f) = track ι (lagRaw f) := rfl

lemma bound_of_bounded (f : ℕ → ℚ_[p]) (hf : (fun n => ι (f n)) ∈ bounded ι) :
    ∃ c : ℝ, ∀ n, ‖f n‖ ≤ c := by
  let := ι.toAlgebra
  obtain ⟨π, hπ⟩ := (Algebra.linearMap ℚ_[p] ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr ι.injective)
  have hπ' (x : ℚ_[p]) : π (ι x) = x := DFunLike.congr_fun hπ x
  suffices ∀ g ∈ bounded ι, ∀ z : ℂ, ∃ c, ∀ n : ℕ, ‖π (z * g n)‖ ≤ c by
    simpa [hπ'] using this _ hf 1
  intro g hg
  induction hg using span_induction with
  | mem x hx =>
    obtain ⟨x, rfl⟩ := hx
    intro z
    refine ⟨‖π z‖, fun n => ?_⟩
    rw [mul_comm]
    change ‖π (algebraMap ℚ_[p] ℂ _ * z)‖ ≤ _
    rw [← Algebra.smul_def, map_smul, smul_eq_mul, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (x n).property
  | zero => exact fun _ => ⟨0, by simp⟩
  | add _ _ _ _ h h' =>
    intro z
    obtain ⟨c,hc⟩ := h z
    obtain ⟨d,hd⟩ := h' z
    exact ⟨c+d, fun n => by
      rw [Pi.add_apply, mul_add, map_add]
      exact (norm_add_le ..).trans (add_le_add (hc n) (hd n))⟩
  | smul r _ _ h => intro z; simpa [← mul_assoc] using h (z*r)

def tone (x : ℂ) : Tracks ι := track ι fun n => x⁻¹ ^ n

lemma lag_tone {x : ℂ} (hx : x ≠ 0) : lag ι (tone ι x) = x • tone ι x := by
  rw [tone, lag_track, ← map_smul]
  apply track_congr_succ
  intro n
  change x⁻¹^n = x * x⁻¹^(n+1)
  rw [pow_succ', mul_inv_cancel_left₀ hx]

lemma tone_or_dual {w : ℕ} (hw : w ≠ 0) {x : ℂ} (hx : x ≠ 0) :
    tone ι x ≠ 0 ∨ tone ι (p.val^w/x) ≠ 0 := by
  by_contra! h
  simp only [tone, track_eq_zero] at h
  let z := ((p.val : ℚ_[p])^w)⁻¹
  obtain ⟨c,hc⟩ := bound_of_bounded ι (fun n => z ^ n) (by
    convert mul_bounded ι h.1 h.2 using 1
    funext n
    rw [Pi.mul_apply, ← mul_pow]
    simp [z, div_eq_mul_inv, inv_mul_cancel_left₀ hx])
  have hz : 1 < ‖z‖ := by
    unfold z
    rw [norm_inv, norm_pow]
    have hp : (p.val : ℚ_[p]) ≠ 0 := by exact_mod_cast p.2.ne_zero
    exact (one_lt_inv₀ (by positivity)).mpr (pow_lt_one₀ (norm_nonneg _) Padic.norm_p_lt_one hw)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt c hz
  rw [← norm_pow] at hn
  exact hn.not_ge (hc n)

/-- Sequence of normalized coefficients along powers of p. -/
def column (w : ℕ) : (ℕ → ℂ) →ₗ[ℂ] Tracks ι where
  toFun a := track ι fun n => a (p.val ^ n) / ((p.val : ℂ)^w)^n
  map_add' a b := by
    rw [← map_add]; congr 1; funext; simp [add_div]
  map_smul' r a := by
    rw [← map_smul]; congr 1; funext; simp [mul_div_assoc]

/-- Quadratic operator test on the normalized column. -/
def Test (w : ℕ) (a : ℕ → ℂ) (t d : ℂ) : Prop :=
  let v := column ι w a
  lag ι (lag ι v) - t • lag ι v + d • v = 0

structure Hecke (p : Nat.Primes) (w : ℕ) (a : ℕ → ℂ) (ε : ℂ) : Prop where
  norm : a 1 = 1
  recurrence (n : ℕ) :
    a (p.val^(n+2)) = a p * a (p.val^(n+1)) - p.val^w*ε*a (p.val^n)

variable {w : ℕ} {a : ℕ → ℂ} {ε x y : ℂ}

/-- Strip off one Euler factor y. Then the column reduces to a geometric sequence. -/
lemma Hecke.strip (ha : Hecke p w a ε) (hs : a p = ε * (x+y))
    (hm : (p.val : ℂ)^w = ε * (x*y)) :
    lag ι (column ι w a) - y • column ι w a = (-y) • tone ι x := by
  have hq : (p.val : ℂ)^w ≠ 0 := pow_ne_zero _ (by exact_mod_cast p.2.ne_zero)
  rw [hm, mul_ne_zero_iff, mul_ne_zero_iff] at hq
  obtain ⟨he,hx,hy⟩ := hq
  simp only [column, LinearMap.coe_mk, AddHom.coe_mk, tone, lag_track]
  rw [← map_smul, ← map_smul, ← map_sub]
  apply track_congr_succ
  intro n
  have hrec (k : ℕ) :
      a (p.val^(k+1)) = ε*x*a (p.val^k) + (ε*y)^(k+1) := by
    induction k with
    | zero => simp only [Nat.zero_add, pow_one, pow_zero, ha.norm, hs]; ring
    | succ k ih => rw [ha.recurrence k, ih, hs, hm, pow_succ _ (k+1)]; ring
  simp only [lagRaw, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, hrec n, hm]
  rw [pow_succ (ε*(x*y)), inv_pow]
  field_simp
  ring

variable {ι} {t d : ℂ}

lemma Test.root (h : Test ι w a t d)
    (ha : Hecke p w a ε) (hs : a p = ε * (x+y)) (hm : (p.val : ℂ)^w = ε * (x*y))
    (hne : tone ι x ≠ 0) :
    x^2 - t*x + d = 0 ∧ (x = y → 2*x - t = 0) := by
  have hq : (p.val : ℂ)^w ≠ 0 := pow_ne_zero _ (by exact_mod_cast p.2.ne_zero)
  rw [hm, mul_ne_zero_iff, mul_ne_zero_iff] at hq
  obtain ⟨_,hx,hy⟩ := hq
  let v := column ι w a
  change lag ι (lag ι v) - t • lag ι v + d • v = 0 at h
  let u := lag ι v - y • v
  have strip : u = (-y) • tone ι x := ha.strip ι hs hm
  have hu : u ≠ 0 := by rw [strip]; exact smul_ne_zero (neg_ne_zero.mpr hy) hne
  have he : lag ι u = x • u := by rw [strip, map_smul, lag_tone ι hx, smul_comm]
  have hroot : x^2 - t*x + d = 0 := by
    have h' : lag ι (lag ι u) - t • lag ι u + d • u = 0 := by
      have hl := congrArg (lag ι) h
      simp only [u, map_add, map_sub, map_smul, map_zero] at hl ⊢
      linear_combination (norm := module) hl - y • h
    rw [he, map_smul, he, smul_smul, smul_smul, ← sub_smul, ← add_smul] at h'
    rw [pow_two]
    exact (smul_eq_zero.mp h').resolve_right hu
  refine ⟨hroot, ?_⟩
  rintro rfl
  suffices (2*x - t) • u = 0 from (smul_eq_zero.mp this).resolve_right hu
  unfold u at he ⊢
  rw [map_sub, map_smul] at he
  linear_combination (norm := module) h - he - hroot • v

/-- Recover the quadratic polynomial from a pair of congruences. -/
theorem frob_quad {a' : ℕ → ℂ} {t' d' : ℂ} (hw : w ≠ 0) (he : ε ≠ 0)
    (ha : Hecke p w a ε)
    (ha' : Hecke p w a' ε⁻¹)
    (hbar : a' p = ε⁻¹ * a p)
    (h : Test ι w a t d)
    (h' : Test ι w a' t' d')
    (ht : t'*d = p.val^w*t)
    (hd : d'*d = (p.val^w)^2) :
    t = ε⁻¹ * a p ∧ d = ε⁻¹ * p.val^w := by
  have claim {x y} (hs : a p = ε * (x+y)) (hm : (p.val : ℂ)^w = ε * (x*y)) :
      x^2 - t*x + d = 0 ∧ (x = y → 2*x - t = 0) := by
    have hq : (p.val : ℂ)^w ≠ 0 := pow_ne_zero _ (by exact_mod_cast p.2.ne_zero)
    rw [hm, mul_ne_zero_iff, mul_ne_zero_iff] at hq
    obtain ⟨_,hx,hy⟩ := hq
    rcases tone_or_dual ι hw hx with hne|hne
    · exact h.root ha hs hm hne
    let z := ε*y
    have hz : z ≠ 0 := mul_ne_zero he hy
    have hzx : (p.val : ℂ)^w = z*x := by rw [hm]; unfold z; ring
    rw [hzx, mul_div_cancel_right₀ _ hx] at hne
    obtain ⟨hr,hj⟩ := h'.root (y := ε*x) ha'
      (by rw [hbar, hs]; unfold z; ring)
      (by rw [hzx]; field_simp) hne
    rw [hzx] at ht hd
    have root : x^2 - t*x + d = 0 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hz)
      linear_combination d * hr + z * ht - hd
    refine ⟨root, fun e => ?_⟩
    specialize hj (by rw [e])
    apply mul_left_cancel₀ (mul_ne_zero hz hx)
    linear_combination 2*z * root - d * hj - ht
  obtain ⟨x,y,hs,hm⟩ : ∃ x y, a p = ε * (x+y) ∧ (p.val : ℂ)^w = ε * (x*y) := by
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (a p ^ 2 - 4 * ε * p.val^w)
      (by decide : 0 < 2)
    refine ⟨(a p + z) / (2*ε), (a p - z) / (2*ε), ?_, ?_⟩
    · field_simp; ring
    · field_simp
      linear_combination hz
  obtain ⟨hx,hj⟩ := claim hs hm
  obtain ⟨hy,-⟩ := @claim y x (hs.trans (by rw [add_comm x y]))
    (hm.trans (by rw [mul_comm x y]))
  have ht : t = x+y := by
    by_cases e : x = y
    · linear_combination e - hj e
    · apply mul_left_cancel₀ (sub_ne_zero.mpr e)
      linear_combination hy - hx
  rw [hs, hm, inv_mul_cancel_left₀ he, inv_mul_cancel_left₀ he]
  exact ⟨ht, by linear_combination hx + x * ht⟩

end OAI.NumberTheory.Transcendence.MumfordTate.CForms.Detector
