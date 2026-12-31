module

public import OAI.NumberTheory.Langlands.LMS.DyadicMix
public import OAI.NumberTheory.Langlands.LMS.Resize.ResizeGaussian

/-!
# Transport of dyadic mixes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.DyadicMix

variable {X Y : Type*} [Dist X] [Dist Y]
    {C D : Ac} [Tensor C] [Rows C] [Tensor D] [Rows D]
    {S : LMS C} {T : LMS D} {A : Row C} {B : Row D}
    {f : X → S A} {t : ℝ} {k : ℕ}

lemma precomp (h : DyadicMix t f k) (i : Y → X)
    (hi : ∀ x y, dist (i x) (i y) = dist x y) :
    DyadicMix t (fun x => f (i x)) k := by
  obtain ⟨m, hd, hm, hg⟩ := h
  refine ⟨fun x => m (fun j => i (x j)), fun _ => hd _, ?_, fun _ => hg _⟩
  intro x y
  simp only [hm, hi]

lemma postcomp_scaled (h : DyadicMix t f k) (p : S A → T B) (s : ℝ)
    (hs : ∀ x y, IsGauss₀ x → IsGauss₀ y → dist (p x) (p y) = s * dist x y)
    (hp : ∀ x, IsGauss₀ x → IsGauss₀ (p x)) :
    DyadicMix (s ^ 2 * t) (fun x => p (f x)) k := by
  obtain ⟨m, hd, hm, hg⟩ := h
  refine ⟨fun x => p (m x), fun x => congrArg p (hd x), ?_, fun x => hp _ (hg x)⟩
  intro x y
  rw [hs _ _ (hg x) (hg y), mul_pow, hm, mul_assoc]

lemma postcomp (h : DyadicMix t f k) (p : S A → T B)
    (hs : ∀ x y, IsGauss₀ x → IsGauss₀ y → dist (p x) (p y) = dist x y)
    (hp : ∀ x, IsGauss₀ x → IsGauss₀ (p x)) :
    DyadicMix t (fun x => p (f x)) k := by
  simpa only [one_pow, one_mul] using
    h.postcomp_scaled p 1 (by simpa only [one_mul]) hp

lemma resize (h : DyadicMix t f k) {s : ℝ} {T : LMS C}
    (r : Resize (S := S) 0 s T) :
    DyadicMix (s ^ 2 * t) (fun x => r (f x)) k :=
  h.postcomp_scaled _ _ (fun x y _ _ => r.dist_eq x y) (fun _ => r.gaussian_apply _)

end OAI.NumberTheory.Langlands.LMS.DyadicMix
