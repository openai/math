module

public import OAI.Yamabe.Surgery.CalibrationData
import OAI.Yamabe.Surgery.CoframeWedgePoint

namespace OAI

set_option autoImplicit false
public noncomputable section
namespace Yamabe.Surgery
open Manifolds

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {n : ℕ}

namespace UnitBallBound

variable {V W : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {g : Gram E} {C D : ℝ} {a b : Alternating E V n}

lemma nonneg (h : UnitBallBound g C a) : 0 ≤ C :=
  (norm_nonneg _).trans (h 0 (by simp))

lemma mono (h : UnitBallBound g C a) (h' : C ≤ D) : UnitBallBound g D a :=
  fun _ hx => (h _ hx).trans h'

lemma mono_gram (h : UnitBallBound g C a) {g' : Gram E} (h' : ∀ x, g x x ≤ g' x x) :
    UnitBallBound g' C a :=
  fun _ hx => h _ fun i => (h' _).trans (hx i)

lemma zero : UnitBallBound g 0 (0 : Alternating E V n) := by
  intro v _
  simp

lemma add (h : UnitBallBound g C a) (h' : UnitBallBound g D b) :
    UnitBallBound g (C + D) (a + b) :=
  fun v hx => (norm_add_le (a v) (b v)).trans (add_le_add (h _ hx) (h' _ hx))

lemma neg (h : UnitBallBound g C a) : UnitBallBound g C (-a) := by
  intro v hx
  simpa using h v hx

lemma sub (h : UnitBallBound g C a) (h' : UnitBallBound g D b) :
    UnitBallBound g (C + D) (a - b) := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg

lemma smul (h : UnitBallBound g C a) (r : ℝ) :
    UnitBallBound g (|r| * C) (r • a) :=
  fun v hx => (norm_smul r (a v)).le.trans
    (mul_le_mul_of_nonneg_left (h _ hx) (norm_nonneg _))

lemma smul_complex {e : Alternating E ℂ n} (h : UnitBallBound g C e) (z : ℂ) :
    UnitBallBound g (‖z‖ * C) (z • e) :=
  fun v hx => (norm_smul z (e v)).le.trans
    (mul_le_mul_of_nonneg_left (h _ hx) (norm_nonneg _))

lemma map (h : UnitBallBound g C a) (L : V →L[ℝ] W) :
    UnitBallBound g (‖L‖ * C) (a.map L) :=
  fun v hx => (L.le_opNorm (a v)).trans
    (mul_le_mul_of_nonneg_left (h _ hx) (norm_nonneg _))

lemma pull (h : UnitBallBound g C a) (L : F →L[ℝ] E) :
    UnitBallBound (g.pull L) C (a.pull L) :=
  fun v hx => h (L ∘ v) hx

variable {e : Alternating E ℂ n}

lemma rePart (h : UnitBallBound g C e) : UnitBallBound g C (Surgery.rePart e) :=
  fun v hx => (Complex.abs_re_le_norm (e v)).trans (h _ hx)

lemma imPart (h : UnitBallBound g C e) : UnitBallBound g C (Surgery.imPart e) :=
  fun v hx => (Complex.abs_im_le_norm (e v)).trans (h _ hx)

lemma conjPart (h : UnitBallBound g C e) : UnitBallBound g C (Surgery.conjPart e) := by
  intro v hx
  simpa using h v hx

lemma complex {a : Alternating E ℝ n} (h : UnitBallBound g C a) :
    UnitBallBound g C (Surgery.complex a) := by
  intro v hx
  simpa using h v hx

lemma complexPair {a b : Alternating E ℝ n} (h : UnitBallBound g C a) (h' : UnitBallBound g D b) :
    UnitBallBound g (C + D) (Surgery.complexPair a b) := by
  simpa [Surgery.complexPair] using h.complex.add (h'.complex.smul_complex Complex.I)

lemma one_iff (a : Alternating E V 1) :
    UnitBallBound g C a ↔ ∀ v, g v v ≤ 1 → ‖a.to1 v‖ ≤ C := by
  refine ⟨fun h v hx => h (fun _ => v) (fun _ => hx), fun h v hx => ?_⟩
  have hv : v = fun _ => v 0 := funext fun i => congrArg v (Subsingleton.elim i 0)
  rw [hv]
  exact h _ (hx 0)

open scoped RealInnerProductSpace

lemma complexGram (e : Alternating E ℂ 1) : UnitBallBound (Surgery.complexGram e) 1 e := by
  rw [one_iff]
  intro v hv
  change ⟪e.to1 v, e.to1 v⟫ ≤ 1 at hv
  rw [real_inner_self_eq_norm_sq] at hv
  exact le_of_sq_le_sq (by rwa [one_pow]) zero_le_one

lemma complexGram_left (e f : Alternating E ℂ 1) : UnitBallBound
    (Surgery.complexGram e + Surgery.complexGram f) 1 e :=
  (complexGram e).mono_gram fun x =>
    le_add_of_nonneg_right (show 0 ≤ ⟪f.to1 x, f.to1 x⟫ by exact real_inner_self_nonneg)

lemma complexGram_right (e f : Alternating E ℂ 1) : UnitBallBound
    (Surgery.complexGram e + Surgery.complexGram f) 1 f := by
  rw [add_comm (Surgery.complexGram e)]
  exact complexGram_left f e

end UnitBallBound

namespace SignedCalibration

variable (e f : Alternating E ℂ 1) (q : ℝ) (l : Alternating E ℝ 1) (n₁ : Alternating E ℂ 3)

lemma bound_e : UnitBallBound (ofFrame e f q l n₁).metric 1 e := UnitBallBound.complexGram_left e f
lemma bound_f : UnitBallBound (ofFrame e f q l n₁).metric 1 f := UnitBallBound.complexGram_right e f

end SignedCalibration
end Yamabe.Surgery

end

end OAI
