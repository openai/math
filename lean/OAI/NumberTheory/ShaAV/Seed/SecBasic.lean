module

public import OAI.NumberTheory.ShaAV.Seed.Sec
public import OAI.NumberTheory.ShaAV.PV.Forms
public import OAI.NumberTheory.ShaAV.Seed.Trace

/-!
# Basic section and fee lemmas
-/

@[expose] public section
noncomputable section

namespace SAV.AV

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Real

variable (X : AV)

/-! ## Sections -/

section

variable [X.Standard]

/-- Linear equivalence converting functions to geometric coordinates. -/
def geoEquiv (n l : ℕ) : (X → ℂ) ≃ₗ[ℂ] (X → ℂ) where
  __ := X.geoLM n l
  invFun f x := f x / X.normer n x ^ l
  left_inv _ := funext fun _ => mul_div_cancel_left₀ _ (pow_ne_zero _ (X.normer_ne_zero _ _))
  right_inv _ := funext fun _ => mul_div_cancel₀ _ (pow_ne_zero _ (X.normer_ne_zero _ _))

lemma geoEquiv_apply (n l : ℕ) (f : X → ℂ) : X.geoEquiv n l f = X.geo n l f := rfl

/-- Section space equivalence with forms. -/
def secEquiv (n l : ℕ) : X.sec n l ≃ₗ[ℂ] X.forms (n^2*l) :=
  (X.geoEquiv n l).ofSubmodule' _

lemma secEquiv_apply (n l : ℕ) (f : X.sec n l) : (X.secEquiv n l f).val = X.geo n l f := rfl

instance sec_finite (n l : ℕ) : FiniteDimensional ℂ (X.sec n l) :=
  Module.Finite.equiv (X.secEquiv n l).symm

lemma finrank_sec (n l : ℕ) :
    Module.finrank ℂ (X.sec n l) = Module.finrank ℂ (X.forms (n ^ 2 * l)) :=
  (X.secEquiv n l).finrank_eq

lemma geo_eq_zero (n l : ℕ) (f : X → ℂ) (x : X) :
    X.geo n l f x = 0 ↔ f x = 0 :=
  mul_eq_zero_iff_left (pow_ne_zero _ (X.normer_ne_zero _ _))

end

lemma geo_mul (n l k : ℕ) (f g : X → ℂ) :
    X.geo n (l+k) (f * g) = X.geo n l f * X.geo n k g := by
  funext
  simp only [geo, pow_add, Pi.mul_apply]
  ring

lemma sec_mul {n l k : ℕ} {f g : X → ℂ}
    (hf : f ∈ X.sec n l) (hg : g ∈ X.sec n k) :
    f * g ∈ X.sec n (l+k) := by
  rw [mem_sec, geo_mul, mul_add]
  exact X.toPV.mul_mem hf hg

lemma sec_pow {n l : ℕ} {f : X → ℂ} (hf : f ∈ X.sec n l) (k : ℕ) :
    f ^ k ∈ X.sec n (l*k) := by
  induction k with
  | zero =>
    rw [pow_zero, mul_zero, mem_sec, mul_zero, show X.geo n 0 1 = 1 by
      funext; simp [geo]]
    exact X.one_mem
  | succ k ih =>
    rw [pow_succ, Nat.mul_succ]
    exact X.sec_mul ih hf

/-! ## Fees -/

@[simp] lemma fee_zero (n l : ℕ) (w : World) (x : X) :
    X.fee n l w 0 x = 0 := by
  simp [fee]

lemma fee_smul (n l : ℕ) (w : World) (c : ℂ) (f : X → ℂ) (x : X) :
    X.fee n l w (c • f) x = w.v c * X.fee n l w f x := by
  rw [fee, fee, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]

lemma fee_mul (n l k : ℕ) (w : World) (f g : X → ℂ) (x : X) :
    X.fee n (l+k) w (f * g) x = X.fee n l w f x * X.fee n k w g x := by
  simp only [fee, meter, Pi.mul_apply, map_mul, pow_add]
  ring

lemma fee_pow (n l k : ℕ) (w : World) (f : X → ℂ) (x : X) :
    X.fee n (l*k) w (f ^ k) x = X.fee n l w f x ^ k := by
  simp only [fee, meter, Pi.pow_apply, map_pow, pow_mul, mul_pow]

section

variable [MetricKit] [X.Standard] [X.Algebraic]

lemma fee_add_le (n l : ℕ) {p : Nat.Primes} (e : Pad p) (f g : X → ℂ) (x : X) :
    X.fee n l (.fin e) (f + g) x ≤ max (X.fee n l (.fin e) f x) (X.fee n l (.fin e) g x) := by
  simp only [fee, Pi.add_apply]
  mist only [X.meter_pos n l (.fin e) x]

lemma fee_sum_le {ι : Type*} {s : Finset ι} {n l : ℕ} {p : Nat.Primes} {e : Pad p}
    {f : ι → X → ℂ} {x : X} {b : ℝ} (hb : 0 ≤ b)
    (hf : ∀ i ∈ s, X.fee n l (.fin e) (f i) x ≤ b) :
    X.fee n l (.fin e) (∑ i ∈ s, f i) x ≤ b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (X.fee_add_le ..).trans <| max_le (hf i (Finset.mem_insert_self ..))
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

end

/-! ## Small sections -/

namespace SmallSec

variable {X} {n l k : ℕ} {act : AutC → X → X} {K L : Amb} {B C : ℝ} {f g : X → ℂ}

lemma smallW (h : X.SmallSec n l act K B f) :
    SmallW (X.meter n l) B f :=
  h.bound

lemma mono (h : X.SmallSec n l act K B f) (hb : B ≤ C) : X.SmallSec n l act K C f :=
  ⟨h.mem, h.cov, h.smallW.mono hb⟩

lemma mono_field (h : X.SmallSec n l act K B f) (hkl : K ≤ L) :
    X.SmallSec n l act L B f :=
  ⟨h.mem, fun _ hg => h.cov _ (hg.mono hkl), h.bound⟩

lemma fin (h : X.SmallSec n l act K B f) {p : Nat.Primes} (e : Pad p) (x : X) :
    X.fee n l (.fin e) f x ≤ 1 :=
  (h.bound _ x).trans_eq exp_zero

lemma arch (h : X.SmallSec n l act K B f) (e : AutC) (x : X) :
    X.fee n l (.inf e) f x ≤ exp B :=
  h.bound _ x

lemma smul (h : X.SmallSec n l act K B f)
    {c : ℂ} (hc : c ∈ K) (hv : ∀ w : World, w.v c ≤ exp (winf C w)) :
    X.SmallSec n l act K (C+B) (c • f) := by
  refine ⟨(X.sec _ _).smul_mem _ h.mem, fun σ hσ x => ?_, h.smallW.smul hv⟩
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, hσ _ hc, h.cov _ hσ x]

lemma mul [MetricKit] [X.Standard] [X.Algebraic]
    (h : X.SmallSec n l act K B f) (j : X.SmallSec n k act K C g) :
    X.SmallSec n (l+k) act K (B+C) (f*g) := by
  refine ⟨X.sec_mul h.mem j.mem, fun σ hσ x => ?_, fun w x => ?_⟩
  · rw [Pi.mul_apply, Pi.mul_apply, map_mul, h.cov _ hσ, j.cov _ hσ]
  · rw [fee_mul, show winf (B+C) w = winf B w + winf C w by cases w; rfl; exact (zero_add _).symm,
      exp_add]
    exact mul_le_mul (h.bound _ _) (j.bound _ _) (X.fee_nonneg ..) (exp_pos _).le

end SmallSec

end SAV.AV
