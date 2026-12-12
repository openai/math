module

public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.DetectorSequence
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.IsTensorProduct
import Mathlib.Tactic.Module

/-!
# From finite-level functionals to ASD congruences

An abstract criterion. We want a theorem about a Frobenius operator F on
a complex space. Assume F matches an operator on an integral p-adic module M.

Suppose we have additive functionals modulo p^(wr) on M. They detect
a sequence of prescribed coefficients on given elements of M. On
F^k-applied elements, they detect *the same coefficients*, shifted
and scaled. Conceptually the functionals thus intertwine Frobenius and
lag after normalization.

It follows that a polynomial relation in F satisfied by a class
gives congruences on the sequence of coefficients, i.e. its normalized
column satisfies that polynomial relation in lag.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.CForms.Detector

variable {p : Nat.Primes} {w : ℕ} {I : Type*}

/-- On a supplied space of (class coordinates, coefficients), pass a
quadratic F-equation on the class to a Test on its coefficients. -/
def Detects (ι : ℚ_[p] →+* ℂ) (w : ℕ)
    (F : Module.End ℂ (I → ℂ))
    (S : Submodule ℂ ((I → ℂ) × (ℕ → ℂ))) : Prop :=
  ∀ v a t d, (v,a) ∈ S → F (F v) - t • F v + d • v = 0 → Test ι w a t d

/-- A pair (v,a) is sensed if, up to scaling the pair, the v comes
from a class of M on whose iterates a is detected. Here u is a common
unit of normalization (i.e. common nonzero constant in ℂ). -/
def Sensed (ι : ℚ_[p] →+* ℂ)
    {M : Type*} [AddCommGroup M] [Module ℤ_[p] M]
    (coord : M →ₗ[ℤ_[p]] (I → ℚ_[p]))
    (φ : M → M) (d : (r : ℕ) → M →+ ZMod (p.val^(w*r))) (u : ℂ)
    (v : I → ℂ) (a : ℕ → ℂ) : Prop :=
  ∃ (x : M) (c : ℂ), c ≠ 0 ∧
    (fun i => ι (coord x i)) = c • v ∧
    ∀ k r, 0 < r+k → ∃ z : ℤ_[p],
      d (r+k) (φ^[k] x) = PadicInt.toZModPow _ z ∧
      ι z = (p.val^w)^k * u * c * a (p.val^r)

namespace Pulse

private lemma red_eq {n : ℕ} (x y : ℤ_[p]) :
    PadicInt.toZModPow n x = PadicInt.toZModPow n y ↔ (p.val : ℤ_[p])^n ∣ x-y := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    Ideal.mem_span_singleton]

lemma red_val {n : ℕ} (x : ZMod (p.val^n)) :
    PadicInt.toZModPow n (x.val : ℤ_[p]) = x := by simp

lemma red_smul {M : Type*} [AddCommGroup M] [Module ℤ_[p] M] {n : ℕ}
    (d : M →+ ZMod (p.val^n)) (z : ℤ_[p]) (x : M) :
    d (z • x) = PadicInt.toZModPow n z * d x := by
  obtain ⟨y,h⟩ := (red_eq z _).mp (red_val _).symm
  conv_lhs => rw [sub_eq_iff_eq_add.mp h]
  rw [← Nat.cast_pow, add_smul, mul_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul,
    map_add, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
    zero_add, ZMod.natCast_zmod_val]

set_option backward.isDefEq.respectTransparency false in
lemma track_tail (ι : ℚ_[p] →+* ℂ) {f g : ℕ → ℂ} (k : ℕ)
    (h : ∀ n, k ≤ n → ∃ z : ℤ_[p], f n - g n = ι z) :
    track ι f = track ι g := by
  choose! z hz using h
  let a := f - g - fun n => ι (z n)
  have ha (n : ℕ) (hn : k ≤ n) : a n = 0 := sub_eq_zero.mpr (hz n hn)
  rw [← sub_eq_zero, ← map_sub, track_eq_zero]
  rw [show f - g = a + fun n => ι (z n) by simp [a]]
  refine add_mem ?_ (integral_bounded ι z)
  let spike (n : ℕ) := fun j : ℕ => ι ((if j=n then 1 else 0 : ℤ_[p]) : ℚ_[p])
  have hs : a = ∑ n ∈ Finset.range k, a n • spike n := by
    funext j
    simp [spike, apply_ite]
    exact ha j
  rw [hs]
  exact Submodule.sum_mem _ (fun n _ => Submodule.smul_mem _ _ (integral_bounded ι _))

variable (ι : ℚ_[p] →+* ℂ)
variable {M : Type*} [AddCommGroup M] (d : (r : ℕ) → M →+ ZMod (p.val^(w*r)))

def readout (x : M) : Tracks ι :=
  track ι fun r => ι ((d r x).val : ℤ_[p]) / ((p.val : ℂ)^w)^r

lemma readout_eq {x : M} {f : ℕ → ℂ} (k : ℕ)
    (h : ∀ r, k ≤ r → ∃ z : ℤ_[p],
      d r x = PadicInt.toZModPow _ z ∧ ι z / (p.val^w)^r = f r) :
    readout ι d x = track ι f := by
  apply track_tail ι k
  intro r hr
  obtain ⟨z,hz,hf⟩ := h r hr
  rw [← hf, ← sub_div]
  obtain ⟨y,hy⟩ := (red_eq _ _).mp ((red_val _).trans hz)
  refine ⟨y, (div_eq_iff ?_).mpr ?_⟩
  · exact pow_ne_zero _ (pow_ne_zero _ (by exact_mod_cast p.2.ne_zero))
  · simpa [pow_mul, mul_comm] using congrArg (fun t : ℤ_[p] => ι t) hy

lemma readout_add (x y : M) :
    readout ι d (x+y) = readout ι d x + readout ι d y := by
  conv_rhs => unfold readout; rw [← map_add]
  apply readout_eq _ _ 0
  intro r _
  refine ⟨(d r x).val + (d r y).val, ?_, ?_⟩
  · rw [map_add, map_add, red_val, red_val]
  · simp [add_div]

variable [Module ℤ_[p] M]

lemma readout_smul (z : ℤ_[p]) (x : M) :
    readout ι d (z • x) = ι z • readout ι d x := by
  conv_rhs => unfold readout; rw [← map_smul]
  apply readout_eq _ _ 0
  intro r _
  refine ⟨z * (d r x).val, ?_, ?_⟩
  · rw [red_smul, map_mul, red_val]
  · simp [mul_div_assoc]

variable [Fintype I]

lemma readout_extends (coord : M →ₗ[ℤ_[p]] (I → ℚ_[p])) (bc : IsBaseChange ℚ_[p] coord) :
    ∃ L : (I → ℂ) →ₗ[ℂ] Tracks ι, ∀ x, readout ι d x = L (fun i => ι (coord x i)) := by
  classical
  let := Module.compHom (Tracks ι) ι
  let := Module.compHom (Tracks ι) (algebraMap ℤ_[p] ℚ_[p])
  have : IsScalarTower ℤ_[p] ℚ_[p] (Tracks ι) :=
    ⟨fun x y z => by rw [Algebra.smul_def, mul_smul]; rfl⟩
  let f : M →ₗ[ℤ_[p]] Tracks ι := {
    toFun := readout ι d
    map_add' := readout_add ι d
    map_smul' := readout_smul ι d }
  let b := Pi.basisFun ℚ_[p] I
  refine ⟨Fintype.linearCombination ℂ (fun i => bc.lift f (b i)), fun x => ?_⟩
  change f x = _
  rw [Fintype.linearCombination_apply, ← bc.lift_eq f x]
  conv_lhs => rw [← b.sum_repr (coord x), map_sum]
  simp only [b, map_smul, Pi.basisFun_repr]
  rfl

lemma exists_sequence_lag (a : ℕ → ℂ) (k : ℕ) :
    ∃ f : ℕ → ℂ, (lag ι ^ k) (column ι w a) = track ι f ∧
      ∀ r, f (r+k) = a (p.val^r) / (p.val^w)^r := by
  induction k with
  | zero => exact ⟨_, by rw [pow_zero]; rfl, by intros; rfl⟩
  | succ k ih =>
    obtain ⟨f,hf,h⟩ := ih
    exact ⟨lagRaw f, by rw [pow_succ', Module.End.mul_apply, hf, lag_track], h⟩

theorem detects (coord : M →ₗ[ℤ_[p]] (I → ℚ_[p])) (bc : IsBaseChange ℚ_[p] coord)
    (φ : M → M) (F : Module.End ℂ (I → ℂ))
    (hF : ∀ x, (fun i => ι (coord (φ x) i)) = F (fun i => ι (coord x i)))
    {u : ℂ} (hu : u ≠ 0) (R : Set ((I → ℂ) × (ℕ → ℂ)))
    (h : ∀ z ∈ R, Sensed ι coord φ d u z.1 z.2) :
    Detects ι w F (Submodule.span ℂ R) := by
  obtain ⟨L,hL⟩ := readout_extends ι d coord bc
  have sense (k : ℕ) (z) (hz : z ∈ Submodule.span ℂ R) :
      L ((F ^ k) z.1) = u • (lag ι ^ k) (column ι w z.2) := by
    induction hz using Submodule.span_induction with
    | zero => simp
    | add x y _ _ h k => simp [h, k, smul_add]
    | smul r x _ h => simp [h, smul_comm r u]
    | mem z hz =>
      obtain ⟨x,c,hc,hx,h⟩ := h z hz
      have e (k : ℕ) :
          (fun i => ι (coord (φ^[k] x) i)) = (F ^ k) (c • z.1) := by
        induction k with
        | zero => rw [pow_zero]; exact hx
        | succ k ih => rw [Function.iterate_succ_apply', hF, ih, pow_succ', Module.End.mul_apply]
      apply smul_right_injective _ hc
      dsimp only
      obtain ⟨f,hf,hf'⟩ := exists_sequence_lag (w := w) ι z.2 k
      rw [← map_smul, ← map_smul, ← e, ← hL, hf, ← map_smul, ← map_smul]
      apply readout_eq _ _ (k+1)
      intro s hs
      obtain ⟨r,rfl⟩ : ∃ r, s = r+k := ⟨s-k, by omega⟩
      obtain ⟨z,hz,hval⟩ := h k r (by omega)
      refine ⟨z,hz,?_⟩
      have hp : (p.val : ℂ) ≠ 0 := by exact_mod_cast p.2.ne_zero
      simp only [Pi.smul_apply, smul_eq_mul, hval, hf', pow_add]
      field_simp

  intro v a t d hv hrel
  have h0 := sense 0 _ hv
  have h1 := sense 1 _ hv
  have h2 := sense 2 _ hv
  simp only [pow_zero, pow_one, pow_two, Module.End.one_apply, Module.End.mul_apply] at h0 h1 h2
  have he := congrArg L hrel
  rw [map_add, map_sub, map_smul, map_smul, h0, h1, h2, map_zero, smul_comm t u,
    smul_comm d u, ← smul_sub, ← smul_add] at he
  exact (smul_eq_zero.mp he).resolve_left hu

end Pulse

end OAI.NumberTheory.Transcendence.MumfordTate.CForms.Detector
