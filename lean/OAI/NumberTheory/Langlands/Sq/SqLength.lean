module

public import OAI.NumberTheory.Langlands.Sq.SqBasic
public import OAI.NumberTheory.Langlands.LengthRanked

/-!
# Length across subquotient relations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Sq

variable {C : Ac} [Abel C] {X Y : C} (q : Sq X Y)

section
variable {G : Type*} [AddCommMonoid G] [PartialOrder G] (ℓ : Length C G)

theorem sb_pull (V : Sb Y) : ℓ.sb (q.pull V) = ℓ.sb V + ℓ.sb q.lo := by
  have hl : q.lo = q.hi.incl.push q.proj.ker := by
    rw [lo, q.pull_eq, Mor.pull_bot]
  rw [q.pull_eq, ℓ.sb_push_monic q.hi.incl_monic, hl, ℓ.sb_push_monic q.hi.incl_monic,
    ℓ.sb_pull, q.proj_epic.range, inf_top_eq]

theorem sb_hi : ℓ.sb q.hi = ℓ Y + ℓ.sb q.lo := by
  rw [hi, q.sb_pull, ℓ.sb_top]

end

variable [Measured C]

theorem rk_pull (V : Sb Y) : rk (q.pull V) = rk V + rk q.lo :=
  q.sb_pull (len C) _

theorem rk_hi : rk q.hi = len C Y + rk q.lo :=
  q.sb_hi (len C)

theorem len_eq : len C Y = rk q.hi - rk q.lo := by
  rw [q.rk_hi, add_sub_cancel_right]

@[simp]
theorem gap_pull (U V : Sb Y) : gap (q.pull U) (q.pull V) = gap U V := by
  rw [gap, ← q.pull_inf, q.rk_pull, q.rk_pull, add_sub_add_right_eq_sub, gap]

@[simp]
theorem dist_pull (U V : Sb Y) : dist (q.pull U) (q.pull V) = dist U V := by
  exact congrArg₂ _ (q.gap_pull _ _) (q.gap_pull _ _)

theorem gap_push_le (U V : Sb X) : gap (q.push U) (q.push V) ≤ gap U V := by
  rw [q.push_eq U, q.push_eq V]
  exact (q.proj.gap_push ..).trans (q.hi.incl.gap_pull ..)

theorem dist_push_le (U V : Sb X) : dist (q.push U) (q.push V) ≤ dist U V :=
  add_le_add (q.gap_push_le ..) (q.gap_push_le ..)

end OAI.NumberTheory.Langlands.Sq
