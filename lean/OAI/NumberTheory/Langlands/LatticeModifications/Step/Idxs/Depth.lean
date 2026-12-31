module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fixed
public import OAI.NumberTheory.Langlands.LatticeModifications.Step.StepIndex

/-! # Elementary formulas for fixed exponents -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Step.Idxs

variable {n : ℕ} {E E' : Type} {A B : List (Step n E)}

lemma wt_nil (a : Idxs ([] : List (Step n E))) : a.wt = 0 :=
  a.depth_zero

lemma depth_cast (e : A = B) (a : Idxs A) :
    (cast e a).depth = a.depth := by cases e; rfl

lemma wt_cast (e : A = B) (a : Idxs A) :
    (cast e a).wt = a.wt := by cases e; rfl

lemma depth_succ_coords (a : Idxs A) (i : ℕ) (hi : i < A.length) :
    a.depth (i+1) = a.depth i + A[i].delta (a.coords[i]'(by simpa)) := by
  rw [a.depth_succ i hi, getElem_coords]

lemma wt_singleton (x : Step n E) (a : x.Idx) : (singleton x a).wt = x.delta a.1 := by
  change (singleton x a).depth (0+1) = _
  simp only [depth_succ_coords (singleton x a) 0 (by simp), depth_zero, coords_singleton, zero_add]
  rfl

lemma depth_join_left (ab : Idxs A × Idxs B) (i : ℕ) (hi : i ≤ A.length) :
    (join A B ab).depth i = ab.1.depth i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [depth_succ_coords _ _ (by simp; omega), depth_succ_coords _ _ hi, ih (by omega)]
    simp only [coords_join,List.getElem_append_left hi,
      List.getElem_append_left (show i < ab.1.coords.length by simpa)]


private lemma depth_join_right₀ (ab : Idxs A × Idxs B) (i : ℕ) (hi : i ≤ B.length) :
    (join A B ab).depth (A.length + i) = ab.1.wt + ab.2.depth i := by
  induction i with
  | zero => rw [add_zero,depth_zero,add_zero,depth_join_left _ _ le_rfl]; rfl
  | succ i ih =>
    rw [← Nat.add_assoc, depth_succ_coords _ _ (by simp; omega), depth_succ_coords _ _ hi,
      ih (by omega), add_assoc]
    simp [List.getElem_append_right]

lemma wt_join (ab : Idxs A × Idxs B) :
    (join A B ab).wt = ab.1.wt + ab.2.wt := by
  rw [wt, List.length_append, depth_join_right₀ _ _ le_rfl]
  rfl

lemma depth_join_right (ab : Idxs A × Idxs B) (i : ℕ) :
    (join A B ab).depth (A.length + i) = ab.1.wt + ab.2.depth i := by
  rcases le_total i B.length with hi|hi
  · exact depth_join_right₀ ab i hi
  rw [depth_last _ _ (by simp [hi]), depth_last _ _ hi, wt_join]

set_option backward.isDefEq.respectTransparency.types false in
lemma delta_rename (f : E ≃ E') (x : Step n E) (I) (e : E) :
    (x.map f).delta I (f e) = x.delta I e := by
  classical
  funext i
  by_cases h : x.factor = e <;> by_cases hi : i ∈ I <;> simp [delta,h,hi]

lemma depth_rename (f : E ≃ E') (a : Idxs A) (e : E) (i : ℕ) :
    (rename f A a).depth i (f e) = a.depth i e := by
  suffices h : ∀ i, i ≤ A.length → (rename f A a).depth i (f e) = a.depth i e by
    rcases le_total i A.length with hi|hi
    · exact h i hi
    rw [depth_last _ _ (by simpa), depth_last _ _ hi, wt, wt, List.length_map]
    exact h _ le_rfl
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    rw [depth_succ_coords _ _ (by simpa), depth_succ_coords _ _ hj, Pi.add_apply,
      Pi.add_apply, ih (by omega)]
    congr 1
    simp only [List.getElem_map,coords_rename]
    exact delta_rename ..

lemma wt_rename (f : E ≃ E') (a : Idxs A) (e : E) :
    (rename f A a).wt (f e) = a.wt e := by
  rw [wt, List.length_map, depth_rename]
  rfl

lemma depth_injective :
    Function.Injective (depth : Idxs A → _) := by
  intro a b eq
  funext i
  have ha := depth_succ a i i.isLt
  rw [eq,depth_succ b i i.isLt] at ha
  have h := add_left_cancel ha
  apply Subtype.ext
  ext j
  have e := congrFun (congrFun h A[i].factor) j
  change A[i].delta (b i).val A[i].factor j = A[i].delta (a i).val A[i].factor j at e
  have criterion (s : Step n E) (I) : j ∈ I ↔ s.delta I s.factor j ≠ 0 := by
    cases hd : s.down <;> simp [delta,hd]
  rw [criterion A[i], criterion (I := (b i).val) A[i], e]

end OAI.NumberTheory.Langlands.LatticeModifications.Step.Idxs
