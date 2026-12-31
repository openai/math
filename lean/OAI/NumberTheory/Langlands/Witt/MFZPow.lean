module

public import OAI.NumberTheory.Langlands.Witt.MF

/-!
# Integral powers of Frobenius
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Witt

private lemma every {P : ℤ → Prop} (base : P 0)
    (step : ∀ i, P (1+i) ↔ P i) (i : ℤ) : P i := by
  induction i using Int.induction_on with
  | zero => exact base
  | succ i ih => rw [add_comm, step]; exact ih
  | pred i ih => rw [← step, add_comm, sub_add_cancel]; exact ih

private lemma semi {R S : Type} [CommRing R] [CommRing S]
    (a : R ≃+* R) (b : S ≃+* S) (f : R → S)
    (h : ∀ x, f (a x) = b (f x)) (i : ℤ) (x : R) :
    f ((a^i) x) = (b^i) (f x) := by
  induction i using every with
  | base => rw [zpow_zero, zpow_zero]; rfl
  | step i =>
    rw [zpow_add, zpow_add, zpow_one, zpow_one]
    change f (a ((a^i) x)) = b ((b^i) (f x)) ↔ _
    rw [h,b.injective.eq_iff]

variable {p : ℕ} [Fact p.Prime]
  {K : Type} [NormedCommRing K] [IsUltrametricDist K] [NormOneClass K]
  [NormPowClass K] [CharP K p] [PerfectRing K p]

local notation "A" => WittVector p (unitBall K)
local notation "R" => Witt.Frame p K
local notation "B" => WB p K
local notation "M" => MF p K

namespace MF

lemma frob_zpow_ofWB (i : ℤ) (x : B) :
    (frob ^ i) (ofWB x) = ofWB ((WB.frob ^ i) x) :=
  (semi _ _ _ (fun x => (frob_ofWB x).symm) i x).symm

lemma frob_zpow_of (i : ℤ) (x : R) :
    (frob ^ i) (of x) = of ((Frame.frob ^ i) x) :=
  (semi _ _ _ (fun x => (frob_of x).symm) i x).symm

lemma norm_frob_zpow (i : ℤ) (x : M) :
    ‖(frob ^ i) x‖ = ‖x‖ ^ ((p : ℝ)^i) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  induction i using every with
  | base => rw [zpow_zero, zpow_zero, Real.rpow_one]; rfl
  | step i =>
    rw [zpow_add, zpow_add₀ hp', zpow_one, zpow_one, mul_comm, Real.rpow_mul (norm_nonneg x),
      Real.rpow_natCast]
    change ‖frob ((frob ^ i) x)‖ = _ ↔ _
    rw [norm_frob,pow_left_inj₀ (norm_nonneg _) (by positivity) hp]

lemma map_frob_zpow {L : Type} [NormedCommRing L] [IsUltrametricDist L] [NormOneClass L]
    [NormPowClass L] [CharP L p] [PerfectRing L p]
    (f : K →+* L) (hf) (i : ℤ) (x : M) :
    map p f hf ((frob ^ i) x) = (frob ^ i) (map p f hf x) :=
  semi _ _ _ (map_frob f hf) i x

end MF

namespace WB

lemma norm_frob_zpow (i : ℤ) (x : B) :
    ‖(frob ^ i) x‖ = ‖x‖ ^ ((p : ℝ)^i) := by
  rw [← MF.norm_ofWB, ← MF.frob_zpow_ofWB, MF.norm_frob_zpow, MF.norm_ofWB]

lemma frob_zpow_teich (i : ℤ) (x : K) :
    (frob ^ i) (teich p x) = teich p ((frobeniusEquiv K p ^ i) x) :=
  (semi (frobeniusEquiv K p) _ (teich p) (fun x => (frob_teich x).symm) i x).symm

lemma frob_zpow_of (i : ℤ) (x : A) :
    (frob ^ i) (of x) = of ((Witt.frob ^ i) x) :=
  (semi _ _ _ (fun x => (frob_of x).symm) i x).symm

end WB
end OAI.NumberTheory.Langlands.Witt
