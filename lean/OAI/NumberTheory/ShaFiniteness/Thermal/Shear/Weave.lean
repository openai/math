module

public import OAI.NumberTheory.ShaFiniteness.Thermal.Regret.Slice
public import OAI.NumberTheory.ShaFiniteness.Thermal.Path.Sort

/-!
## Abstract shear

Shift a track by amounts decreasing along a chain of walls. A submodular
functional on the resulting track is majorized by the sum of increments on
the cells.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Thermal

open Filter

variable {L : Type*} [Lattice L] [BoundedOrder L] {k : ℕ}

structure Loom (L : Type*) [Lattice L] [BoundedOrder L] (k : ℕ) where
  wall : Fin (k+1) → L
  mono : Monotone wall
  zero : wall 0 = ⊥
  last : wall (Fin.last _) = ⊤
  shift : Fin k → ℝ
  anti : Antitone shift

namespace Loom
variable (w : Loom L k) (x : Fin k → L)

/-- Weave prefix. -/
def row : Fin (k+1) → L := Fin.induction ⊥ (fun j a => a ⊔ (x j ⊓ w.wall j.succ))

lemma row_zero : w.row x 0 = ⊥ := by simp [row]
lemma row_succ (j : Fin k) :
    w.row x j.succ = w.row x j.castSucc ⊔ (x j ⊓ w.wall j.succ) := by simp [row]

lemma row_le (j) : w.row x j ≤ w.wall j := by
  induction j using Fin.induction with
  | zero => rw [row_zero]; exact bot_le
  | succ j ih =>
    rw [row_succ]
    exact sup_le (ih.trans (w.mono Fin.castSucc_lt_succ.le)) inf_le_right

lemma row_ge (j) {a} (h : ∀ i, i.succ ≤ j → a ≤ x i) : a ⊓ w.wall j ≤ w.row x j := by
  cases j using Fin.cases with
  | zero => simp [row_zero, w.zero]
  | succ j =>
    rw [row_succ]
    exact le_sup_of_le_right (inf_le_inf_right _ (h j le_rfl))

def weave := w.row x (Fin.last _)

lemma weave_mono : Monotone w.weave := by
  intro x y h
  suffices ∀ j, w.row x j ≤ w.row y j from this _
  intro j
  induction j using Fin.induction with
  | zero => simp [row_zero]
  | succ j ih =>
    rw [row_succ, row_succ]
    exact sup_le_sup ih (inf_le_inf_right _ (h j))

lemma weave_const (a) : w.weave (fun _ => a) = a := by
  apply le_antisymm
  · suffices ∀ j, w.row (fun _ => a) j ≤ a from this _
    intro j
    induction j using Fin.induction with
    | zero => simp [row_zero]
    | succ j ih => rw [row_succ]; exact sup_le ih inf_le_left
  · simpa [weave, w.last] using w.row_ge (fun _ => a) (Fin.last _) (fun _ _ => le_refl a)

lemma inf_row (hx : Antitone x) (j : Fin k) :
    w.row x j.castSucc ⊓ (x j ⊓ w.wall j.succ) = x j ⊓ w.wall j.castSucc :=
  le_antisymm (le_inf (inf_le_right.trans inf_le_left) (inf_le_left.trans (w.row_le _ _)))
    (le_inf (w.row_ge x _ fun _ h => hx (le_of_lt h))
      (inf_le_inf_left _ (w.mono Fin.castSucc_lt_succ.le)))

lemma charge (hx : Antitone x) {f} (hf : Submod f) :
    f (w.weave x) - f ⊥ ≤
      ∑ j, (f (x j ⊓ w.wall j.succ) - f (x j ⊓ w.wall j.castSucc)) := by
  have tel := sum_rises (fun j => f (w.row x j))
  rw [row_zero] at tel
  rw [weave, ← tel]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [row_succ, ← w.inf_row x hx j]
  linear_combination hf (w.row x j.castSucc) (x j ⊓ w.wall j.succ)

variable (X : Track L)

def thread (z : ℝ) (j) := X (z + -w.shift j)

lemma thread_anti (z) : Antitone (w.thread X z) :=
  fun _ _ h => X.anti (add_le_add_right (neg_le_neg (w.anti h)) z)

@[simps] def shear : Track L where
  atZ z := w.weave (w.thread X z)
  anti _ _ h := w.weave_mono (fun _ => X.anti (add_le_add_left h _))
  finite := ((Set.Finite.pi' fun _ => X.finite).image w.weave).subset (by
    rintro _ ⟨z,rfl⟩; exact ⟨_, fun _ => ⟨_,rfl⟩, rfl⟩)
  low := by
    have h : ∀ᶠ z in atBot, ∀ j, w.thread X z j = ⊤ :=
      eventually_all.mpr fun j => (X.later _).low
    exact h.mono fun _ e => (congrArg _ (funext e)).trans (w.weave_const _)
  high := by
    have h : ∀ᶠ z in atTop, ∀ j, w.thread X z j = ⊥ :=
      eventually_all.mpr fun j => (X.later _).high
    exact h.mono fun _ e => (congrArg _ (funext e)).trans (w.weave_const _)

lemma shear_error (v : OAI.NumberTheory.HeckeWeil.AR.Val L) {t} (t0 : 0 ≤ t) (h : ∀ j, |w.shift j| ≤ t) :
    error v X (w.shear X) ≤ 2*t * (v ⊤ - v ⊥) := by
  apply error_interleave _ _ _ t0
  · intro z
    rw [shear_atZ, ← w.weave_const (X _)]
    apply w.weave_mono
    exact fun j => X.anti (add_le_add_right ((neg_le_abs _).trans (h j)) z)
  · intro z
    rw [shear_atZ, ← w.weave_const (X _)]
    apply w.weave_mono
    intro j
    exact X.anti (by linarith only [(le_abs_self _).trans (h j)])

end Loom
end OAI.NumberTheory.ShaFiniteness.Thermal
