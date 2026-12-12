module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# Graded letters and finite word support

For a number field, we use an alphabet of low letters (weight 1) and high letters
(one per infinite place and weight ≥2). For an action by matrices where each letter
raises by its weight and only finitely many letters act, matrix entries evaluated
on words give elements of the free associative algebra, here simply sums of words.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.PathSpan

open NumberField

/-- Alphabet of observations. The number on a high letter counts from weight 2. -/
inductive Letter (F J : Type) [Field F] where
  | low (j : J)
  | high (v : InfinitePlace F) (k : ℕ)

variable {F J : Type} [Field F]

def Letter.wt : Letter F J → ℕ
  | .low _ => 1
  | .high _ k => k + 2

def weight (w : List (Letter F J)) : ℕ := (w.map Letter.wt).sum

@[simp] lemma Letter.wt_low (j : J) : (low (F := F) j).wt = 1 := rfl
@[simp] lemma Letter.wt_high (v : InfinitePlace F) (k : ℕ) :
    (high (J := J) v k).wt = k + 2 := rfl

lemma Letter.wt_pos (a : Letter F J) : 0 < a.wt := by cases a <;> simp

@[simp] lemma weight_nil : weight ([] : List (Letter F J)) = 0 := rfl

@[simp] lemma weight_cons (a : Letter F J) (w : List (Letter F J)) :
    weight (a :: w) = a.wt + weight w := rfl

@[simp] lemma weight_append (w v : List (Letter F J)) :
    weight (w ++ v) = weight w + weight v := by simp [weight]

lemma length_le_weight (w : List (Letter F J)) : w.length ≤ weight w := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.length_cons, weight_cons]
    have := a.wt_pos
    omega

lemma support_finite_of_low [NumberField F] {f : Letter F J → ℂ}
    (hl : {j | f (.low j) ≠ 0}.Finite) {N : ℕ} (hw : ∀ a, f a ≠ 0 → a.wt ≤ N) :
    (Function.support f).Finite := by
  have hv : (Set.univ : Set (InfinitePlace F)).Finite := Set.finite_univ
  refine ((hl.image (Letter.low (F := F))).union
    ((hv.prod (Set.finite_Iic N)).image fun p => Letter.high (J := J) p.1 p.2)).subset ?_
  intro a ha
  cases a with
  | low j => exact Or.inl ⟨j, ha, rfl⟩
  | high v k =>
    have hk := hw _ ha
    rw [Letter.wt_high] at hk
    exact Or.inr ⟨(v,k), ⟨Set.mem_univ _, show k ≤ N by omega⟩, rfl⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma prod_cons_ne_zero {M : Letter F J → Matrix ι ι ℂ} {a w i j}
    (h : ((a :: w).map M).prod i j ≠ 0) :
    ∃ k, M a i k ≠ 0 ∧ (w.map M).prod k j ≠ 0 := by
  rw [List.map_cons, List.prod_cons, Matrix.mul_apply] at h
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨k, mul_ne_zero_iff.mp hk⟩

lemma prod_weight {M : Letter F J → Matrix ι ι ℂ} {d : ι → ℤ}
    (hM : ∀ a i j, M a i j ≠ 0 → d i = d j + a.wt)
    {w : List (Letter F J)} {i j} (h : (w.map M).prod i j ≠ 0) :
    d i = d j + weight w := by
  induction w generalizing i with
  | nil =>
    have : i = j := by simpa [Matrix.one_apply] using h
    simp [this]
  | cons a w ih =>
    obtain ⟨k, h1, h2⟩ := prod_cons_ne_zero h
    rw [hM _ _ _ h1, ih h2, weight_cons, Nat.cast_add]
    omega

lemma prod_support_finite {M : Letter F J → Matrix ι ι ℂ} {d : ι → ℤ}
    (hM : ∀ a i j, M a i j ≠ 0 → d i = d j + a.wt)
    (hf : ∀ i j, {a | M a i j ≠ 0}.Finite)
    (i j : ι) :
    (Function.support fun w : List (Letter F J) => (w.map M).prod i j).Finite := by
  have aux (n : ℕ) (i : ι) :
      {w : List (Letter F J) | (w.map M).prod i j ≠ 0 ∧ w.length ≤ n}.Finite := by
    induction n generalizing i with
    | zero =>
      exact (Set.finite_singleton []).subset fun w hw => by simpa using hw.2
    | succ n ih =>
      refine ((Set.finite_iUnion fun k =>
        ((hf i k).prod (ih k)).image (fun p => p.1 :: p.2)).insert []).subset ?_
      rintro (_|⟨a,w⟩) ⟨hw, hn⟩
      · exact Set.mem_insert _ _
      obtain ⟨k, h1, h2⟩ := prod_cons_ne_zero hw
      exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr
        ⟨k, (a,w), ⟨h1, h2, Nat.succ_le_succ_iff.mp hn⟩, rfl⟩)
  refine (aux ((d i - d j).toNat) i).subset ?_
  intro w hw
  change (w.map M).prod i j ≠ 0 at hw
  have := prod_weight hM hw
  exact ⟨hw, (length_le_weight w).trans (by omega)⟩

end OAI.NumberTheory.Transcendence.MixedTate.PathSpan
