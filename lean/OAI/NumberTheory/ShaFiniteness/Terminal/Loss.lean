module

public import OAI.NumberTheory.ShaFiniteness.Flags.Push

/-!
# Sorting loss of a graded map
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR

namespace Terminal
variable {L M : Type*} [RankLat L] [RankLat M] {p : ℝ} {f g : L → M}

/-- Loss measured on sup (or on inf). -/
def loss (f : L → M) (x y : L) : ℝ :=
  len (f (x ⊔ y)) - len (f x ⊔ f y)

lemma loss_two (h : Grade p f) (x y : L) :
    2 * loss f x y = p * dist x y - dist (f x) (f y) := by
  have v := len_val (f x) (f y)
  rw [h.len_eq, h.len_eq] at v
  rw [dist_eq_d1, dist_eq_d1, d1_eq_sub, d1_eq_sub, loss, h.len_eq]
  linarith only [v, congrArg (p * ·) (len_val x y)]

lemma loss_invariant (hf : Grade p f) (hg : Grade p g) {x y : L}
    (h : dist (f x) (f y) = dist (g x) (g y)) : loss f x y = loss g x y := by
  linarith [loss_two hf x y, loss_two hg x y]

lemma loss_sort (h : Grade p f) (x y : L) :
    dist (f (x ⊓ y)) (f x ⊓ f y) + dist (f (x ⊔ y)) (f x ⊔ f y) = 2 * loss f x y := by
  rw [loss_two h, dist_eq_d1, dist_eq_d1, dist_eq_d1, dist_eq_d1,
    d1_of_le (le_inf (h.mono inf_le_left) (h.mono inf_le_right)),
    d1_of_ge (sup_le (h.mono le_sup_left) (h.mono le_sup_right)),
    d1_eq_sub, d1_eq_sub, h.len_eq, h.len_eq]
  ring

lemma sort_le (hf : Grade p f) (hg : Grade p g) (a b c d : L) :
    dist (f (a ⊓ c)) (g (b ⊓ d)) + dist (f (a ⊔ c)) (g (b ⊔ d)) ≤
      dist (f a) (g b) + dist (f c) (g d) + 2 * loss f a c + 2 * loss g b d := by
  refine (add_le_add (dist_triangle4_right _ _ (f a ⊓ f c) (g b ⊓ g d))
    (dist_triangle4_right _ _ (f a ⊔ f c) (g b ⊔ g d))).trans ?_
  have h := d1_sort (f a) (f c) (g b) (g d)
  simp_rw [← dist_eq_d1] at h
  linarith only [h, loss_sort hf a c, loss_sort hg b d]

end Terminal
end OAI.NumberTheory.ShaFiniteness
