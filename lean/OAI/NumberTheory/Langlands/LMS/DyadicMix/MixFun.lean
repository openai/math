module

public import OAI.NumberTheory.Langlands.LMS.DyadicMix

/-!
# Dyadic mixture composed before and after
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.DyadicMix

variable {C D : Ac} [Tensor C] [Rows C] [Tensor D] [Rows D]
  {S : LMS C} {T : LMS D} {A : Row C} {B : Row D}
  {X Y : Type*} [Dist X] [Dist Y] {t : ℝ} {f : X → S A} {l : ℕ}

theorem gauss (h : DyadicMix t f l) (x) : IsGauss₀ (f x) := by
  obtain ⟨m, hd, -, hg⟩ := h
  exact hd x ▸ hg _

theorem pre (h : DyadicMix t f l) (g : Y → S A)
    (i : Y → X) (he : ∀ y, f (i y) = g y)
    (hd : ∀ y z, dist (i y) (i z) = dist y z) :
    DyadicMix t g l := by
  obtain ⟨m, hm, hdist, hg⟩ := h
  exact ⟨fun y => m (fun j => i (y j)),
    fun y => (hm _).trans (he y),
    fun y z => by simp only [hdist, hd],
    fun y => hg _⟩

theorem post (h : DyadicMix t f l) (g : X → T B)
    (i : S A → T B) (he : ∀ x, i (f x) = g x)
    (hg : ∀ x, IsGauss₀ x → IsGauss₀ (i x))
    (s : ℝ)
    (hd : ∀ x y, IsGauss₀ x → IsGauss₀ y →
      dist (i x) (i y) ^ 2 = s * dist x y ^ 2) :
    DyadicMix (s * t) g l := by
  obtain ⟨m, hm, hdist, hgauss⟩ := h
  exact ⟨fun x => i (m x),
    fun x => (congrArg i (hm x)).trans (he x),
    fun x y => by rw [hd _ _ (hgauss x) (hgauss y), hdist, mul_assoc],
    fun x => hg _ (hgauss x)⟩

end OAI.NumberTheory.Langlands.LMS.DyadicMix
