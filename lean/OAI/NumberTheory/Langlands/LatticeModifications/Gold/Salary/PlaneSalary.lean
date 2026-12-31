module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Centered
public import OAI.NumberTheory.Langlands.LatticeModifications.Bay.PlaneLaw

/-!
# Fixed contact: chord law for salary

Analog of `Salary.yew_chord`, with the same proof (adapted code in lieu
of refactoring the high-usage original). Normalize the box fees by a
common translation, then use the PlaneLaw implication on joint prices.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gold

open PIT Supply Custodian Clerk Ministry
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Worth.Mask S} {e : Eagle s Ω}
  {I : Type} {M : Machine I} {L : Lamps M} {r : PIT.Station I} {h : Holders L}
  {Q : Floor r h e}
  {Λ : Type*} [Lattice Λ] [Ranked Λ] [BT Λ]
  {price : (s.Pair → ℝ) → Λ} {b : Client M} {m : ℝ}

namespace Salary
open Bay Set
variable (d : Bool) (a : Worth.Mask S) (z : Set s.q.Pair) {t₀ fee : ℝ}

private lemma plane_small (hf : 0 ≤ fee) (t : ℝ) {k} (hk : 0 ≤ k) :
    SmallFee (plane s d a z t₀ fee t k) := by
  classical
  unfold plane
  apply (((Flat.const fee).pick (Flat.const 0) _).add (Flat.const k)).small
  · intro x
    exact add_nonneg (ite_nonneg hf le_rfl) hk
  · intro x
    exact ite_eq_or_eq ..

variable (w : Salary Q b m price)
include w

private lemma plane_chord (y : PlaneLaw r Q.D Q.Z) (ht₀ : 0 < t₀)
    (hf : 0 ≤ fee) (B : ℝ) :
    Chord (fun t ↦ wage price (plane s d a z t₀ fee t B)) := by
  intro t T u ht hT hu x r v e e'
  let p := plane s d a z t₀ fee
  let C := max r v - B
  have k : 0 ≤ B + C - r := by dsimp [C]; linarith [le_max_left r v]
  have K : 0 ≤ B + C - v := by dsimp [C]; linarith [le_max_right r v]
  have k' : 0 ≤ B + C - ((1-u)*r+u*v) := by
    nlinarith [mul_nonneg hu.1 K, mul_nonneg (sub_nonneg.mpr hu.2) k]
  have eq t r (k : 0 ≤ B + C - r) :
      shift (wage price (p t B)) r = shift (price (p t (B+C-r))) C := by
    have e : (fun x ↦ p t B x + (C-r)) = p t (B+C-r) := by ext; unfold p plane; ring
    have h : SmallFee (fun x ↦ p t B x + (C-r)) := e ▸ plane_small (t₀ := t₀) d a z hf t k
    rw [Wage.pay w.quotes h, e, shift_shift, sub_add_cancel]
  rw [eq _ _ k] at e
  rw [eq _ _ K] at e'
  rw [eq _ _ k']
  have h1 := plane_small (t₀ := t₀) d a z hf t k
  have h2 := plane_small (t₀ := t₀) d a z hf T K
  apply (le_inf e e').trans
  rw [← shift_inf, ← w.quotes.both h1 h2]
  apply shift_mono (w.clipped (h1.sup h2) (plane_small (t₀ := t₀) d a z hf _ k') _) le_rfl
  rw [show B+C-((1-u)*r+u*v) = (1-u)*(B+C-r)+u*(B+C-v) by ring]
  exact y d a z t₀ fee ht₀ hf ht hT k K hu

lemma centered (y : PlaneLaw r Q.D Q.Z) : Centered (salary Ω price) := by
  classical
  intro d c t ht Z F hF
  convert plane_chord d (Ω ⊓ c) Z w y ht (neg_nonneg.mpr hF) F using 1
  ext x
  unfold Duty.box Duty.base
  change wage _ _ = _
  congr 1
  ext p
  unfold Duty.zone plane
  simp only [salary, fit, mem_inter_iff, mem_preimage, mem_ofPred_eq, pick, ht.not_ge, false_or]
  simp only [and_comm]
  rw [ite_add]
  simp only [neg_add_cancel, zero_add]

end Salary
end OAI.NumberTheory.Langlands.LatticeModifications.Gold
