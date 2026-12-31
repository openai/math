module

public import OAI.NumberTheory.Langlands.LMS.Mix.Space.Additive
import OAI.NumberTheory.Langlands.LMSStable

/-!
# Pure rows in mixed space
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Mix

open scoped Ac

universe u

variable {C : Ac.{u}} [Tensor C] [Rows C] [Rows.Mixable C]
  {X Y Z : C} {A B D : Row C} {g : Rows.Grade C}
  {S : LMS C}

namespace Space

theorem ext_row {x y : Space S A.obj} (h : x A.grade = y A.grade) : x = y := by
  funext g
  by_cases hg : g = A.grade
  · exact hg ▸ h
  · exact (Fiber.sub (by simpa)).elim ..

open Classical in
def atGrade (S : LMS C) (A : Row C) : Space S A.obj ≃o Fiber S A.grade A.obj where
  toFun x := x A.grade
  invFun y g := if h : A.grade = g then h ▸ y else 0
  left_inv x := ext_row (by simp)
  right_inv y := by simp
  map_rel_iff' {x y} := by
    change x A.grade ≤ y A.grade ↔ _
    refine ⟨fun h g => ?_, fun h => h _⟩
    by_cases hg : g = A.grade
    · exact hg ▸ h
    · exact ((Fiber.sub (by simpa)).elim ..).le

def put (S : LMS C) (A : Row C) : S A ≃o Space S A.obj :=
  ((atGrade S A).trans (Fiber.read S (Part.self A))).symm

theorem read_put (x : S A) :
    Fiber.read S (Part.self A) (put S A x A.grade) = x :=
  (put S A).symm_apply_apply x

@[simp] theorem put_zero : put S A 0 = 0 := by
  apply ext_row
  apply (Fiber.read S (Part.self A)).injective
  rw [read_put, zero_apply, Fiber.read_zero]

theorem put_shift (x : S A) (t) : put S A (shift x t) = shift (put S A x) t := by
  apply ext_row
  apply (Fiber.read S (Part.self A)).injective
  rw [read_put, shift_apply, Fiber.read_offset, read_put]

theorem rk_put (x : S A) : rk (put S A x) = A.dim * rk x := by
  rw [rk_eq, total, supp_row, Finset.sum_singleton, Fiber.val_eq (Part.self A), read_put]

theorem dist_sq_put (x y : S A) :
    dist (put S A x) (put S A y) ^ 2 = A.dim * dist x y ^ 2 := by
  rw [dist_sq, total, supp_row, Finset.sum_singleton, Fiber.dsq_eq (Part.self A),
    read_put, read_put]

private def here (h : A.grade = g) : Part g A.obj A where
  grade := h
  inc := aid _
  pr := aid _
  splits := by simp
  univ _ _ := by simp

private theorem read_here (h : A.grade = g) (x : S A) :
    Fiber.read S (here h) (put S A x g) = x := by
  subst g
  exact read_put x

variable {x : S A} {y : S B}

theorem put_arr (h : A.Same B) {f} :
    Arr (put S A x) f (put S B y) ↔ S.Stable h x f y := by
  have step {g} (k : A.grade = g) :
      Fiber.Arr (put S A x g) f (put S B y g) ↔ S.Stable h x f y := by
    rw [Fiber.arr_iff (here k) (here (h.grade_eq.symm.trans k)), read_here, read_here]
    simp [Part.map, here]
  refine ⟨fun a => (step rfl).mp (a.app _), fun a => ⟨fun g => ?_⟩⟩
  by_cases k : g = A.grade
  · exact (step k.symm).mpr a
  · exact Fiber.arr_left (by simpa)

variable (x y)

theorem put_act (e : A.Iso B) :
    put S B (S.act e x) = tr e.toIsoA (put S A x) :=
  (tr_eq ((put_arr e.same).mpr (S.stable_act ..))
    ((put_arr e.same.symm).mpr (S.stable_act_inv ..))).symm

theorem put_sum (h : A.Same B) :
    put S h.sum (S.sum h x y) = pair (put S A x) (put S B y) :=
  eq_pair
    ((put_arr h.left.symm).mpr (S.stable_fst ..))
    ((put_arr h.right.symm).mpr (S.stable_snd ..))
    ((put_arr h.left).mpr (S.stable_inl ..))
    ((put_arr h.right).mpr (S.stable_inr ..))

/-- Every arrow is a sum of paths through pure rows. -/
theorem Arr.paths {x : Space S X} {y : Space S Y} {f} (h : Arr x f y)
    (P : Mor X Y → Prop) (zero : P 0) (add : ∀ f g, P f → P g → P (f + g))
    (atom : ∀ (A : Row C) (z : S A) f g,
      Arr x f (put S A z) → Arr (put S A z) g y → P (f ≫ₐ g)) : P f := by
  have sand (Z : C) (z : Space S Z) (f g) (hf : Arr x f z) (hg : Arr z g y) :
      P (f ≫ₐ g) := by
    induction Z using inductWrite with
    | zero _ hz =>
      rw [hz.eq_to f]
      simpa
    | row A =>
      obtain ⟨_, rfl⟩ := (put S A).surjective z
      exact atom _ _ _ _ hf hg
    | add _ _ k ih ik =>
      obtain ⟨a, b, rfl⟩ := pair_sep k z
      have ha := ih a _ _ (hf.seq (pair_fst ..)) ((pair_inl ..).seq hg)
      have hb := ik b _ _ (hf.seq (pair_snd ..)) ((pair_inr ..).seq hg)
      have m := add _ _ ha hb
      rw [Mor.seq_assoc, Mor.seq_assoc f bip.snd, ← Mor.seq_add, ← Mor.seq_assoc bip.fst,
        ← Mor.seq_assoc bip.snd, ← Mor.add_seq, bip.total, Mor.aid_seq] at m
      exact m
    | iso _ _ e ih =>
      obtain ⟨a, rfl⟩ := tr_surjective e z
      simpa using ih a _ _ (hf.seq (tr_inv e a)) ((tr_hom e a).seq hg)
  simpa using sand _ y f (aid Y) h (arr_id.mpr le_rfl)

end Space
end OAI.NumberTheory.Langlands.LMS.Mix
