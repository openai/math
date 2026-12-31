module

public import OAI.Combinatorics.Langlands.LatExpr.Value

/-!
# Comparing expression colengths
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw

variable {L M : Type*} [Lattice L] [OrderTop L] [Ranked L]
  [Lattice M] [OrderTop M] [Ranked M]

/-- An upper bound on colength inflation and sub-commutation with
lattice operations (monotone and preserves sup). -/
structure Upper (f : L → M) (r : ℝ) : Prop where
  sup (x y) : f (x ⊔ y) = f x ⊔ f y
  col (x) : gap ⊤ (f x) ≤ r * gap ⊤ x

namespace Upper

open Combinatorics.Langlands

variable {f : L → M} {r : ℝ} (h : Upper f r) {ι : Type*}

include h

theorem mono : Monotone f :=
  fun _ _ le => sup_eq_right.mp <| by rw [← h.sup, sup_of_le_right le]

theorem col_eval (e : LatExpr ι) {x : ι → L} {y : ι → M}
    (le : ∀ i, f (x i) ≤ y i) :
    gap ⊤ (e.eval y) ≤ r * gap ⊤ (e.eval x) :=
  (gap_anti_right (e.eval_sub f (fun _ _ => (h.sup _ _).le)
    (fun _ _ => le_inf (h.mono inf_le_left) (h.mono inf_le_right)) le) _).trans (h.col _)

theorem col_eval_add (e : LatExpr ι) {x : ι → L} {y : ι → M}
    {c : ι → ℝ} (le : ∀ i, gap (f (x i)) (y i) ≤ c i) :
    gap ⊤ (e.eval y) ≤ r * gap ⊤ (e.eval x) + e.cost c :=
  (gap_triangle ⊤ (e.eval (f ∘ x)) (e.eval y)).trans
    (add_le_add (h.col_eval e (fun _ => le_refl _)) (e.gap_eval_le_cost le))

variable {N : Type*} [Lattice N] [OrderTop N] [Ranked N]

/-- Compare through the map on the other side which preserves lattice
operations and scales colength exactly. The leaf errors are given
proportionally to its scale. -/
theorem compare (e : LatExpr ι) (g : N → M) (s : ℝ)
    (sup : ∀ x y, g (x ⊔ y) = g x ⊔ g y)
    (inf : ∀ x y, g (x ⊓ y) = g x ⊓ g y)
    (col : ∀ x, gap ⊤ (g x) = s * gap ⊤ x)
    {x : ι → L} {z : ι → N} (c : ι → ℝ)
    (le : ∀ i, gap (f (x i)) (g (z i)) ≤ s * c i) :
    s * (gap ⊤ (e.eval z) - e.cost c) ≤ r * gap ⊤ (e.eval x) := by
  rw [mul_sub, ← col, e.eval_eq g sup inf (g := g ∘ z) (fun _ => rfl),
    e.cost_hom (s * ·) (mul_add _) c]
  exact sub_le_iff_le_add.mpr (h.col_eval_add e le)

end Upper
end OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw
