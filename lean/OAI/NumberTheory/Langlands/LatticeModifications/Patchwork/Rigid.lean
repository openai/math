module

public import OAI.NumberTheory.Langlands.LatticeModifications.Covers

/-!
# Cover on entire stock is equality (focused extension)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Patchwork

variable {α : Type} [DecidableEq α] {N : Ac.{0}} [Tensor N]
  {k : Finset α} {r s : Graded N (α → ℤ)}

private lemma missing (a : r.Focused k) {g} (n : ¬ Housed k g) : r.v g = 0 :=
  a g (by rintro ⟨w,h,rfl⟩; exact n (.deg h))

open scoped Ac

lemma rigid (a : r.Focused k) (b : s.Focused k) (c : r.Covers s k) : r = s := by
  have e : r.v = s.v := by
    funext g
    by_cases h : Housed k g
    · exact c.obj h
    rw [missing a h, missing b h]
  have z {g} (n : ¬ Housed k g) : IsZeroA (r.v g) := by
    rw [missing a n]; exact .zero _
  cases r with | mk v u m =>
  cases s with | mk v' u' m' =>
  cases e
  have : u = u' := IsoA.ext c.unit.eq
  cases this
  have : @m = @m' := by
    funext x y t d
    by_cases hx : Housed k x
    case neg =>
      have Z : IsZeroA (v x ⊗ₒ v y) := (tRight _).map_isZero (z hx)
      rw [Z.eq_from (m d), Z.eq_from (m' d)]
    by_cases hy : Housed k y
    case neg =>
      have Z : IsZeroA (v x ⊗ₒ v y) := (tLeft _).map_isZero (z hy)
      rw [Z.eq_from (m d), Z.eq_from (m' d)]
    exact (c.mul d hx hy).eq
  cases this
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Patchwork
