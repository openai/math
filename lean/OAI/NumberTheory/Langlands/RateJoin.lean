module

public import OAI.NumberTheory.Langlands.RateAtlas

/-!
# Monoidality of joining and coherence under rate refinement
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Lab

variable {k m : ℕ} {a b w : PosReal}

namespace RateCopies

lemma ne_zero (h : RateCopies k a w) : k ≠ 0 := by
  rintro rfl
  apply w.2.ne
  simpa using (show ((0 : ℕ) : ℝ) * a = w from h)

lemma pos (h : RateCopies k a w) : 0 < k := Nat.pos_of_ne_zero h.ne_zero

lemma one (h : RateCopies 1 a w) : a = w := by
  unfold RateCopies at h
  exact Subtype.ext (by simpa using h)

lemma exists_of_pos (hk : 0 < k) (a : PosReal) : ∃ w, RateCopies k a w :=
  ⟨⟨(k : ℝ) * a, mul_pos (Nat.cast_pos.mpr hk) a.2⟩, rfl⟩

lemma exists_copy (hk : 0 < k) (w : PosReal) : ∃ a, RateCopies k a w := by
  have h : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  refine ⟨⟨(w : ℝ) / k, div_pos w.2 h⟩, ?_⟩
  exact mul_div_cancel₀ _ h.ne'

lemma unique (h : RateCopies k a b) (g : RateCopies k a w) : b = w :=
  Subtype.ext (Eq.trans (Eq.symm h) g)

@[elab_as_elim, induction_eliminator]
theorem induction {a : PosReal} {motive : ∀ {k w}, RateCopies k a w → Prop}
    (one : motive (.refl a))
    (step : ∀ {k b w} (h : RateCopies k a b) (g : a + b = w), motive h → motive (h.step g))
    {k w} (h : RateCopies k a w) : motive h := by
  induction k generalizing w with
  | zero => exact absurd rfl h.ne_zero
  | succ k ih =>
    by_cases hk : k = 0
    · subst k
      obtain rfl := h.one
      exact one
    obtain ⟨b, hb⟩ := exists_of_pos (Nat.pos_of_ne_zero hk) a
    exact step hb ((hb.step rfl).unique h) (ih hb)

end RateCopies

namespace RateAtlas

variable {K : LabelKit} (R : RateAtlas K) {A B : Lab finiteKit}

lemma gate_join (h : a + b = w) (e : Gate A B) (x) :
    (R w).gate e (R.join h A x) =
      R.join h B ((R a).gate e x.1, (R b).gate e x.2) :=
  R.map_join h e.toMap x

lemma join_diag (h : a + b = w) (x : A) :
    R.join h A ((R a).diag x, (R b).diag x) = (R w).diag x := by
  let z := ((R a).unit (), (R b).unit ())
  have H (w : PosReal) y : (R w).map (.const finiteKit.unit A x) y = (R w).diag x :=
    (R w).read_ext fun i => by simp
  simpa only [H] using
    (R.map_join h (.const finiteKit.unit A x) z).symm

lemma join_unit (h : a + b = w) :
    R.join h finiteKit.unit ((R a).unit (), (R b).unit ()) = (R w).unit () :=
  R.join_diag (A := finiteKit.unit) h ()

lemma symm_mul_join (h : a + b = w) (A B) (x) :
    ((R w).mul A B).symm (R.join h (A.prod B) x) =
      (R.join h A ((((R a).mul A B).symm x.1).1, (((R b).mul A B).symm x.2).1),
       R.join h B ((((R a).mul A B).symm x.1).2, (((R b).mul A B).symm x.2).2)) :=
  Prod.ext (R.map_join h (.fst A B) x) (R.map_join h (.snd A B) x)

lemma join_mul (h : a + b = w) (A B) (x y) :
    R.join h (A.prod B) ((R a).mul A B x, (R b).mul A B y) =
      (R w).mul A B (R.join h A (x.1, y.1), R.join h B (x.2, y.2)) := by
  apply ((R w).mul A B).symm.injective
  simp [symm_mul_join]

lemma mul_join (h : a + b = w) (A B) (x y) :
    (R w).mul A B (R.join h A x, R.join h B y) =
      R.join h (A.prod B) ((R a).mul A B (x.1, y.1), (R b).mul A B (x.2, y.2)) :=
  (R.join_mul h A B (x.1, y.1) (x.2, y.2)).symm

lemma pick_one' (a : PosReal) (i : Fin 1) (A) (x) : R.pick (.refl a) i A x = x := by
  rw [Subsingleton.elim i 0, pick_one]

lemma pick_map (h : RateCopies k a w) (i : Fin k) (f : Map A B) (x) :
    R.pick h i B ((R w).map f x) = (R a).map f (R.pick h i A x) := by
  induction h with
  | one => rw [pick_one', pick_one']
  | step h g ih =>
    obtain ⟨y, rfl⟩ := (R.join g A).surjective x
    rw [map_join]
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [pick_zero R h g, pick_zero R h g]
    · rw [pick_succ R h g, pick_succ R h g, ih]

lemma pick_inj (h : RateCopies k a w) (A) {x y} (e : ∀ i, R.pick h i A x = R.pick h i A y) :
    x = y := by
  induction h with
  | one => simpa only [pick_one] using e 0
  | step h g ih =>
    obtain ⟨X, rfl⟩ := (R.join g A).surjective x
    obtain ⟨Y, rfl⟩ := (R.join g A).surjective y
    refine congrArg _ (Prod.ext ?_ (ih fun i => ?_))
    · simpa only [pick_zero R h g] using e 0
    · simpa only [pick_succ R h g] using e i.succ

lemma pick_surj (h : RateCopies k a w) (A) (x : Fin k → R a A) :
    ∃ y, ∀ i, R.pick h i A y = x i := by
  induction h with
  | one =>
    refine ⟨x 0, fun i => ?_⟩
    rw [Subsingleton.elim i 0, pick_one]
  | step h g ih =>
    obtain ⟨y, hy⟩ := ih (fun i => x i.succ)
    refine ⟨R.join g A (x 0, y), Fin.cases (R.pick_zero h g A _) fun i => ?_⟩
    rw [pick_succ R h g, hy]

lemma pick_bijective (h : RateCopies k a w) (A) :
    Function.Bijective (fun y i => R.pick h i A y) := by
  refine ⟨fun _ _ e => R.pick_inj h A (congrFun e), fun x => ?_⟩
  obtain ⟨y, hy⟩ := R.pick_surj h A x
  exact ⟨y, funext hy⟩

lemma pick_gate (h : RateCopies k a w) (i : Fin k) (f : Gate A B) (x) :
    R.pick h i B ((R w).gate f x) = (R a).gate f (R.pick h i A x) :=
  R.pick_map h i f.toMap x

lemma pick_mul (h : RateCopies k a w) (i : Fin k) (A B) (x) :
    R.pick h i (A.prod B) ((R w).mul A B x) =
      (R a).mul A B (R.pick h i A x.1, R.pick h i B x.2) := by
  obtain ⟨y, rfl⟩ := ((R w).mul A B).symm.surjective x
  apply ((R a).mul A B).symm.injective
  simp
  exact Prod.ext (R.pick_map h i (.fst A B) y).symm (R.pick_map h i (.snd A B) y).symm

end RateAtlas

end OAI.NumberTheory.Langlands
