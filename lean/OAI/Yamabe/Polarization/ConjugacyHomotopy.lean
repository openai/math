module

public import OAI.Yamabe.Manifolds.Lie.GeneralLinear
import OAI.Yamabe.Manifolds.SmoothGroupHom.SmoothGroups
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Algebra.Group.Commute.Units

/-!
Homotopies through complex structures commuting with a prescribed set of operators and
criteria for contracting a conjugacy orbit.
-/

namespace OAI

public section

namespace Yamabe.Polarization.OrbitHomotopy
open Manifolds

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {X : Type*} [TopologicalSpace X] [Space X]

/-- Complex structure with commutation conditions. -/
@[expose] def CompatibleStructure (S : Set A) (J : A) : Prop := J ^ 2 = -1 ∧ ∀ z ∈ S, Commute J z

/-- Smoothly deform through complex structures satisfying the conditions.
Time is unrestricted. -/
@[expose] def Homotopic (S : Set A) (J K : X → A) : Prop :=
  ∃ H : ℝ × X → A, Smooth ⊤ H ∧ (∀ p, CompatibleStructure S (H p)) ∧
    (∀ x, H (0, x) = J x) ∧ (∀ x, H (1, x) = K x)

variable {S : Set A}

theorem Homotopic.const {J : A} (h : CompatibleStructure S J) :
    Homotopic S (fun _ : X => J) (fun _ => J) :=
  ⟨fun _ => J, smooth_const, fun _ => h, fun _ => rfl, fun _ => rfl⟩

private theorem CompatibleStructure.arc {J K : A} (h : CompatibleStructure S J)
    (h' : CompatibleStructure S K)
    (ha : J * K = -(K * J)) {a b : ℝ} (he : a ^ 2 + b ^ 2 = 1) : CompatibleStructure S (a • J + b • K) := by
  constructor
  · rw [pow_two, add_mul, mul_add, mul_add]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [ha, ← pow_two J, ← pow_two K, h.1, h'.1, mul_comm a b, smul_neg _ (K * J),
      add_assoc, neg_add_cancel_left, ← add_smul, ← pow_two, ← pow_two, he, one_smul]
  · exact fun z hz => ((h.2 z hz).smul_left _).add_left ((h'.2 z hz).smul_left _)

open Real in
theorem Homotopic.arc {J K : A} (h : CompatibleStructure S J) (h' : CompatibleStructure S K)
    (ha : J * K = -(K * J)) :
    Homotopic S (fun _ : X => J) (fun _ => K) := by
  have hf : Smooth ⊤ (fun t : ℝ => cos (t * (π / 2)) • J + sin (t * (π / 2)) • K) :=
    .of_contDiff (by fun_prop)
  refine ⟨_, hf.comp smooth_fst, fun p => h.arc h' ha (cos_sq_add_sin_sq _), ?_, ?_⟩ <;> simp

variable {J K L : X → A}

theorem Homotopic.symm (h : Homotopic S J K) : Homotopic S K J := by
  obtain ⟨F, hF, hg, h0, h1⟩ := h
  exact ⟨fun p => F (1 - p.1, p.2), hF.comp ((smooth_const.sub smooth_fst).prodMk smooth_snd),
    fun _ => hg _, by simp [h1], by simp [h0]⟩

open Real in
theorem Homotopic.trans (h : Homotopic S J K) (h' : Homotopic S K L) : Homotopic S J L := by
  obtain ⟨F, sF, gF, F0, F1⟩ := h
  obtain ⟨G, sG, gG, G0, G1⟩ := h'
  let a (t : ℝ) := smoothTransition (t + t)
  let b (t : ℝ) := 1 - a (1 - t)
  have a_one (t : ℝ) (ht : 1 ≤ t + t) : a t = 1 := smoothTransition.one_of_one_le ht
  have a0 : a 0 = 0 := by simp [a]
  have a1 : a 1 = 1 := a_one _ (by norm_num)
  refine ⟨fun p => F (a p.1, p.2) - F (1, p.2) + G (b p.1, p.2), ?_, ?_, ?_, ?_⟩
  · have sa : Smooth ⊤ a := (Smooth.of_contDiff smoothTransition.contDiff).comp (smooth_id.add smooth_id)
    have sb : Smooth ⊤ b := smooth_const.sub (sa.comp (smooth_const.sub smooth_id))
    exact ((sF.comp ((sa.comp smooth_fst).prodMk smooth_snd)).sub
      (sF.comp (smooth_const.prodMk smooth_snd))).add (sG.comp ((sb.comp smooth_fst).prodMk smooth_snd))
  · intro p
    dsimp only
    rcases le_total 1 (p.1 + p.1) with ht | ht
    · rw [a_one p.1 ht, sub_self, zero_add]
      apply gG
    · rw [show b p.1 = 0 from sub_eq_zero.mpr (a_one _ (by linarith)).symm, G0, F1,
        sub_add_cancel]
      apply gF
  · simp [b, a0, a1, F0, F1, G0]
  · simp [b, a0, a1, G1]

omit [NormedAlgebra ℝ A] in
private theorem CompatibleStructure.conj {J : A} (h : CompatibleStructure S J) (u : Aˣ)
    (hu : ∀ z ∈ S, Commute (u : A) z) :
    CompatibleStructure S (u * J * ↑u⁻¹) := by
  refine ⟨?_, fun z hz => ((hu z hz).mul_left (h.2 z hz)).mul_left ?_⟩
  · calc
      _ = u * J ^ 2 * ↑u⁻¹ := by simp [pow_two, mul_assoc]
      _ = -1 := by simp [h.1]
  · exact (hu z hz).units_inv_left

variable [CompleteSpace A] {u v : X → Aˣ}

private theorem Homotopic.conj (h : Homotopic S J K)
    (su : Smooth ⊤ u) (hu : ∀ x, ∀ z ∈ S, Commute (u x : A) z) :
    Homotopic S (fun x => u x * J x * ↑(u x)⁻¹) (fun x => u x * K x * ↑(u x)⁻¹) := by
  obtain ⟨F, hF, hg, h0, h1⟩ := h
  have sq : Smooth ⊤ (fun p : ℝ × X => u p.2) := su.comp smooth_snd
  exact ⟨fun p => u p.2 * F p * ↑(u p.2)⁻¹,
    ((smooth_units_iff.mp sq).mul hF).mul (b := fun p => ↑(u p.2)⁻¹) (smooth_units_iff.mp sq.ginv),
    fun _ => (hg _).conj _ (hu _), by simp [h0], by simp [h1]⟩

/-- Family of units stabilizing the deformation class of J. -/
structure PreservesHomotopyClass (S : Set A) (J : A) (u : X → Aˣ) : Prop where
  smooth : Smooth ⊤ u
  commutes : ∀ x, ∀ z ∈ S, Commute (u x : A) z
  homotopic : Homotopic S (fun x => u x * J * ↑(u x)⁻¹) (fun _ => J)

variable {B C : A}

theorem PreservesHomotopyClass.mul (hu : PreservesHomotopyClass S B u)
    (hv : PreservesHomotopyClass S B v) :
    PreservesHomotopyClass S B (u * v) where
  smooth := hu.smooth.gmul hv.smooth
  commutes x z hz := (hu.commutes x z hz).mul_left (hv.commutes x z hz)
  homotopic := by
    simpa only [Pi.mul_apply, Units.val_mul, mul_inv_rev, mul_assoc] using
      (hv.homotopic.conj hu.smooth hu.commutes).trans hu.homotopic

theorem PreservesHomotopyClass.of_path (h : Homotopic S (fun _ : X => B) (fun _ => C))
    (su : Smooth ⊤ u) (hu : ∀ x, ∀ z ∈ S, Commute (u x : A) z) (hc : ∀ x, Commute (u x : A) C) :
    PreservesHomotopyClass S B u := by
  have g := h.conj su hu
  have e (x : X) : u x * C * ↑(u x)⁻¹ = C := by rw [(hc x).eq]; simp
  simp only [e] at g
  exact ⟨su, hu, g.trans h.symm⟩

end Yamabe.Polarization.OrbitHomotopy

end

end OAI
