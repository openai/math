module

public import OAI.NumberTheory.Transcendence.Curves.Paths.TWordsExp
public import OAI.NumberTheory.Transcendence.Curves.Integrals.Shuffle
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Letter operations on series

Restriction (`Series.relabel`) to an alphabet mapping into the given one;
homogeneous series supported in degree one; cancellation computing
the inverse of a shuffle solution.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

variable {α β γ R S : Type*} {b c : Bound}

namespace Series

section Relabel

variable [CommSemiring R] (i : β → α)

private theorem relabel_apply_aux (f : Series R α b) (l : List β) :
    (of (fun w => f (w.map i)) : Series R β b) l = f (l.map i) := by
  by_cases h : b.Allows l.length
  · rw [of_apply _ h]
  · rw [apply_long _ h, apply_long _ (by simpa)]

def relabel : Series R α b →ₐ[R] Series R β b where
  toFun f := of (fun w => f (w.map i))
  map_one' := by ext l h; simp [one_apply, h]
  map_zero' := by ext l h; simp [h]
  map_add' := by intros; ext l h; simp [h]
  map_mul' f g := by
    refine ext fun l hl => ?_
    rw [of_apply _ hl, mul_apply _ _ hl, mul_apply _ _ (by simpa)]
    simp only [sum_splits, List.length_map, relabel_apply_aux, List.map_take, List.map_drop]
  commutes' := by intro; ext l h; simp [h]

@[simp] theorem relabel_apply (f : Series R α b) (l : List β) :
    relabel i f l = f (l.map i) :=
  relabel_apply_aux ..

@[simp] theorem aug_relabel (f : Series R α b) :
    aug (relabel i f) = aug f :=
  relabel_apply _ _ []

@[simp] theorem relabel_id (f : Series R α b) :
    relabel id f = f := ext fun _ _ => by simp

theorem relabel_relabel (j : γ → β) (f : Series R α b) :
    relabel j (relabel i f) = relabel (i ∘ j) f :=
  ext fun _ _ => by simp

@[simp] theorem trunc_relabel (h : c ≤ b) (f : Series R α b) :
    trunc h (relabel i f) = relabel i (trunc h f) :=
  ext fun _ hl => by simp [hl]

@[simp] theorem map_relabel [CommSemiring S] (φ : R →+* S) (f : Series R α b) :
    map φ (relabel i f) = relabel i (map φ f) :=
  ext fun _ _ => by simp

@[simp] theorem relabel_const (r : R) :
    relabel i (const r) = (const r : Series R β b) :=
  ext fun _ _ => by simp [const_apply]

end Relabel

section

variable [CommRing R] (i : β → α) (f : Series R α b)

@[simp] theorem relabel_antipode :
    relabel i (antipode f) = antipode (relabel i f) :=
  ext fun _ _ => by simp

@[simp] theorem relabel_pos :
    relabel i (pos f) = pos (relabel i f) := by simp [pos_eq]

@[simp] theorem relabel_univariate (a : ℕ → R) :
    relabel i (univariate a f) = univariate a (relabel i f) := by
  refine ext fun l hl => ?_
  rw [relabel_apply, univariate_apply, univariate_apply, ← relabel_apply]
  simp

@[simp] theorem relabel_exp [Algebra ℚ R] :
    relabel i (exp f) = exp (relabel i f) :=
  relabel_univariate ..

@[simp] theorem relabel_log [Algebra ℚ R] :
    relabel i (log f) = log (relabel i f) :=
  relabel_univariate ..

end

section

variable [CommSemiring R]

/-- Series supported on singletons. -/
def letters (a : α → R) : Series R α b :=
  of fun
  | [j] => a j
  | _ => 0

variable (a : α → R)

@[simp] theorem letters_nil :
    (letters a : Series R α b) [] = 0 := by simp [letters]

@[simp] theorem aug_letters :
    aug (letters a : Series R α b) = 0 := letters_nil a

@[simp] theorem letters_singleton (j : α) (h : b.Allows 1) :
    (letters a : Series R α b) [j] = a j :=
  of_apply _ h

theorem letters_eq_zero {l : List α} (hl : l.length ≠ 1) :
    (letters a : Series R α b) l = 0 := by
  by_cases h : b.Allows l.length
  · rw [letters, of_apply _ h]
    split
    · exact (hl rfl).elim
    · rfl
  · exact apply_long _ h

@[simp] theorem letters_cons_cons (i j : α) (l : List α) :
    (letters a : Series R α b) (i :: j :: l) = 0 :=
  letters_eq_zero a (by simp)

@[simp] theorem relabel_letters (i : β → α) :
    relabel i (letters a) = (letters (a ∘ i) : Series R β b) := by
  refine ext fun l h => ?_
  rcases l with _|⟨_, _|_⟩ <;> simp_all

@[simp] theorem trunc_letters (h : c ≤ b) :
    trunc h (letters a) = (letters a : Series R α c) := trunc_of ..

@[simp] theorem map_letters [CommSemiring S] (φ : R →+* S) :
    map φ (letters a) = (letters (φ ∘ a) : Series S α b) := by
  refine ext fun l h => ?_
  rcases l with _|⟨_, _|_⟩ <;> simp_all

theorem letters_mul (f : Series R α b) (j : α) (l : List α)
    (hl : b.Allows (l.length+1)) :
    (letters a * f : Series R α b) (j :: l) = a j * f l := by
  have : b.Allows 1 := hl.mono (by omega)
  rw [mul_apply _ _ hl, sum_splits_cons]
  dsimp
  cases l with
  | nil => simp [this]
  | cons => rw [sum_splits_cons]; simp [this]

theorem mul_letters (f : Series R α b) (l : List α) (j : α)
    (hl : b.Allows (l.length+1)) :
    (f * letters a : Series R α b) (l ++ [j]) = f l * a j := by
  rw [mul_apply _ _ (by simpa)]
  have : b.Allows 1 := hl.mono (by omega)
  rw [Finset.sum_eq_single_of_mem (l, [j]) (by simp)]
  · rw [letters_singleton _ _ this]
  · rintro ⟨m, n⟩ h hne
    dsimp
    rw [letters_eq_zero, mul_zero]
    rintro hn
    obtain ⟨k, rfl⟩ := List.length_eq_one_iff.mp hn
    simp at h
    exact hne (by simp [h])

@[simp] theorem letters_zero :
    letters (fun _ => 0) = (0 : Series R α b) := by
  refine ext fun l h => ?_
  rcases l with _|⟨_, _|_⟩ <;> simp_all

theorem letters_smul (r : R) :
    letters (fun i => r * a i) = r • (letters a : Series R α b) := by
  refine ext fun l h => ?_
  rcases l with _|⟨_, _|_⟩ <;> simp_all

@[simp] theorem letters_pi_single [DecidableEq α] (j : α) :
    letters (Pi.single j 1) = (X j : Series R α b) := by
  refine ext fun l h => ?_
  rcases l with _|⟨_, _|_⟩ <;> simp_all [Pi.single_apply, X_apply, eq_comm]

theorem mul_singleton (f g : Series R α b) (j : α) :
    (f * g) [j] = aug f * g [j] + f [j] * aug g := by
  by_cases h : b.Allows [j].length
  · rw [mul_apply _ _ h, sum_splits_cons]; simp [aug_apply]
  · simp [apply_long _ h]

end

end Series

section

open Series

variable [CommRing R]

private def shuffleAlternating (f : List α → R) (u l : List α) : R :=
  ∑ p ∈ splits l, (-1) ^ p.1.length * shuffleSum f (p.1.reverse ++ u) p.2

private theorem alt_cons (f : List α → R) (u : List α) (b : α) (l : List α) :
    shuffleAlternating f u (b :: l) =
      shuffleSum f u (b :: l) - shuffleAlternating f (b :: u) l := by
  rw [shuffleAlternating, sum_splits_cons, shuffleAlternating]
  simp [pow_succ, sub_eq_add_neg]

private theorem alt_left (f : List α → R) (a : α) (u l : List α) :
    shuffleAlternating f (a :: u) l = shuffleSum (fun v => f (a :: v)) u l := by
  induction l generalizing a u with
  | nil => simp [shuffleAlternating]
  | cons _ _ ih => rw [alt_cons, ih, shuffleSum_cons_cons, add_sub_cancel_right]

private theorem alt_nil (f : List α → R) (a : α) (l : List α) :
    shuffleAlternating f [] (a :: l) = 0 := by
  rw [alt_cons, alt_left]
  simp

namespace IsShuffle

variable {f : Words R α} (h : IsShuffle f)
include h

theorem aug : Series.aug f = 1 := h.nil

theorem isUnit : IsUnit f := Series.isUnit_iff.mpr (by rw [h.aug]; exact isUnit_one)

theorem antipode_mul : antipode f * f = 1 := by
  refine ext fun l hl => ?_
  cases l with
  | nil => simp [h.nil]
  | cons a l =>
    rw [mul_apply _ _ hl]
    simpa [one_apply, shuffleAlternating, h.shuffle, mul_assoc] using alt_nil f a l

theorem inverse_eq_antipode : Ring.inverse f = antipode f :=
  h.isUnit.mul_right_cancel (by rw [h.antipode_mul, Ring.inverse_mul_cancel _ h.isUnit])

theorem mul_antipode : f * antipode f = 1 := by
  rw [← h.inverse_eq_antipode, Ring.mul_inverse_cancel _ h.isUnit]

end IsShuffle

end

end OAI.NumberTheory.Transcendence.Curves

namespace OAI.NumberTheory.Transcendence.Curves.Series

variable {α R : Type*} {b : Bound} [CommRing R] [Algebra ℚ R]

/-- The polynomial path `t ↦ exp (t • f)`. -/
def expPoly (f : Series R α b) : Series (Polynomial R) α b :=
  exp ((Polynomial.X : Polynomial R) • map Polynomial.C f)

omit [Algebra ℚ R] in
theorem eval_map_C (f : Series R α b) (t : R) :
    map (Polynomial.evalRingHom t) (map Polynomial.C f) = f :=
  ext fun _ _ => by simp

@[simp] theorem eval_expPoly (f : Series R α b) (t : R) :
    map (Polynomial.evalRingHom t) (expPoly f) = exp (t • f) := by
  rw [expPoly, map_exp, map_smul_coeff, eval_map_C]
  simp

theorem eval_expPoly_apply (f : Series R α b) (l : List α) (t : R) :
    (expPoly f l).eval t = exp (t • f) l := by
  rw [← eval_expPoly f t, map_apply]
  rfl

end OAI.NumberTheory.Transcendence.Curves.Series
