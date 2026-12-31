module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Guard

/-!
# Coarse reading on a single cycle

Stable under jitter of at most cost 40.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular

lemma Usual.section {A B : Type*} [Finite A] [Finite B] [Nonempty A]
    {p : A × B → Prop} {ε : ℝ} (h : Usual ε p) :
    ∃ a, Usual ε (fun b => p (a,b)) := by
  classical
  cases nonempty_fintype A
  cases nonempty_fintype B
  rw [iff_sum, Fintype.sum_prod_type] at h
  by_contra! hn
  apply not_lt_of_ge h
  rw [Fintype.card_prod, Nat.cast_mul, mul_left_comm,
    ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    (fun a _ => lt_of_not_ge (mt iff_sum.mpr (hn a)))

namespace ZCoarse

variable {n M : ℕ} {L : ℝ}

/-- Width and stability. -/
structure Good (L : ℝ) (f : ZMod n → ZMod n) : Prop where
  close (x) : |((f x).val : ℝ) - x.val| ≤ cost L 61
  stable : Usual (cost L (-18)) (fun x => ∀ u : ℤ, |(u : ℝ)| ≤ cost L 40 → f (x + (u : ZMod n)) = f x)

/-- Remainder in block of width M with offset. -/
def rem (a : ZMod M) (x : ZMod n) : ZMod M := a + x.val

/-- Block reading. -/
def block (a : ZMod M) (x : ZMod n) : ZMod n :=
  (max 0 ((x.val : ℤ) - (rem a x).val) : ℤ)

section

variable [NeZero n] [NeZero M]

lemma close (a : ZMod M) (x : ZMod n) :
    |((block a x).val : ℝ) - x.val| ≤ M := by
  suffices h : |((block a x).val : ℤ) - x.val| ≤ M by exact_mod_cast h
  have := x.val_lt
  have := (rem a x).val_lt
  rw [block, ZMod.val_intCast, Int.emod_eq_of_lt (by omega) (by omega), abs_le]
  omega

lemma stable {R : ℝ} {a : ZMod M} {x : ZMod n}
    (hg : Guard R x) (hg' : Guard R (rem a x))
    (u : ℤ) (hu : |(u : ℝ)| ≤ R) : block a (x + (u : ZMod n)) = block a x := by
  have h : rem a (x + (u : ZMod n)) = rem a x + u := by
    unfold rem
    rw [← Int.cast_natCast, hg.val_add hu, Int.cast_add, Int.cast_natCast, add_assoc]
  unfold block
  rw [h, hg'.val_add hu, hg.val_add hu, add_sub_add_right_eq_sub]

end

/-- The chosen coarse reading. -/
def coarse (L : ℝ) : ZMod n → ZMod n :=
  Classical.epsilon (Good L)

lemma good (L : ℝ) (n : ℕ) [Tall L] [Huge L n] : Good L (coarse L (n := n)) := by
  obtain ⟨M,hM,hM₁,hM₂⟩ := exists_mesh_size L 60 (by decide)
  have : NeZero M := ⟨hM.ne'⟩
  have := huge_neZero L n
  have hg : Usual (cost L (-19)) (fun z : ZMod M × ZMod n => Guard (cost L 40) (rem z.1 z.2)) :=
    Usual.fiber' (fun x => (usual_guard_cost (i := 40) (by decide) hM₁).equiv
      (Equiv.addRight (x.val : ZMod M)))
  obtain ⟨a,ha⟩ := hg.section
  have hx := usual_guard_cost (i := 40) (by decide) (Huge.huge (L := L) (n := n))
  apply Classical.epsilon_spec
  exact ⟨block a, fun x => (close a x).trans hM₂, (hx.meet ha).imp fun _ h => stable h.1 h.2⟩

end ZCoarse
end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
