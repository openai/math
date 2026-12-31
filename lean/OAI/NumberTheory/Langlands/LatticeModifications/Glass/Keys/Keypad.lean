module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Tune

/-!
# Finite gaps
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass


open Crystal.Singer

/-- A finite gap scale. -/
structure Keys where
  notes : Finset ℝ
  zero : 0 ∈ notes
  nonneg {x} : x ∈ notes → 0 ≤ x

namespace Keys

variable (q : Keys)

abbrev Key := {x // x ∈ q.notes}

def root : q.Key := ⟨0, q.zero⟩

instance : Nonempty q.Key := ⟨q.root⟩

def through (x : ℝ) := q.notes.filter (· ≤ max 0 x)

lemma some_through (x) : (q.through x).Nonempty :=
  ⟨0, Finset.mem_filter.mpr ⟨q.zero, le_max_left ..⟩⟩

def press (x : ℝ) : q.Key :=
  ⟨(q.through x).max' (q.some_through x), Finset.mem_of_mem_filter _ (Finset.max'_mem ..)⟩

lemma press_le (x : ℝ) : (q.press x).1 ≤ max 0 x :=
  (Finset.mem_filter.mp (Finset.max'_mem _ (q.some_through x))).2

lemma le_press {x} {a : q.Key} (h : a.1 ≤ max 0 x) : a ≤ q.press x :=
  Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨a.2, h⟩)

lemma press_mono : Monotone q.press :=
  fun _ _ h => q.le_press ((q.press_le _).trans (max_le_max_left _ h))

@[simp] lemma press_exact (a : q.Key) : q.press a = a :=
  le_antisymm ((q.press_le _).trans (max_le (q.nonneg a.2) le_rfl)) (q.le_press (le_max_right ..))

lemma press_zero : q.press 0 = q.root := q.press_exact q.root

/-- Finite quantization with spare billing margin.
Here `η` is an inflation **factor**, greater than 1. -/
structure Scale (η : ℝ) where
  δ : ℝ
  pos : 0 < δ
  book : Finset Pitch
  trim (f : q.Key → ℝ) (h : ∀ x, f x ∈ Set.Icc 0 (1+δ)) (anti : Antitone f) :
    ∃ p ∈ book,
      (∀ x : ℝ, f (q.press x) + δ ≤ η * p.atGap x) ∧
      ∀ x y : ℝ, q.press x < q.press y →
        f (q.press x) - f (q.press y) + δ ≤ η * (p.atGap x - p.atGap y)

lemma scale_exists (η : ℝ) (he : 1 < η) : Nonempty (q.Scale η) := by
  classical
  let m := Fintype.card q.Key
  obtain ⟨δ, dp, db⟩ := exists_pos_mul_lt (sub_pos.mpr he) (3 + 2 * (m : ℝ))
  let N := ⌊(1+δ)/δ⌋₊ + 1
  let n (x : q.Key) := Finset.univ.filter (x ≤ ·)
  have ηp := zero_lt_one.trans he
  let make (v : q.Key → Fin N) (x : q.Key) :=
    δ * (v x).val + 2 * δ * (1 + (n x).card)
  let J := {v : q.Key → Fin N // Antitone v}
  have sub : Antitone n := by
    simp only [Antitone, n, Finset.subset_iff, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact fun _ _ h _ => le_trans h
  have mono (v : J) : Antitone (make v.1) := by
    intro x y h
    have g : n y ⊆ n x := sub h
    have a : (v.1 y).val ≤ (v.1 x).val := v.2 h
    unfold make
    gcongr
  let ask (v : J) : Pitch :=
   { atGap x := make v.1 (q.press x)/η
     anti := fun _ _ h => div_le_div_of_nonneg_right (mono v (q.press_mono h)) ηp.le
     nonneg x := by unfold make; positivity
     le_one x := by
       apply (div_le_one ηp).mpr
       set a := q.press x
       have z : (n a).card ≤ m := Finset.card_le_univ _
       have b : (v.1 a).val ≤ ⌊(1+δ)/δ⌋₊ := Nat.le_of_lt_succ (v.1 a).isLt
       have c : ((v.1 a).val : ℝ) ≤ (1+δ)/δ :=
         (Nat.cast_le.mpr b).trans (Nat.floor_le (by positivity))
       unfold make
       linarith [(le_div_iff₀ dp).mp c,
         mul_le_mul_of_nonneg_left (Nat.cast_le.mpr z) dp.le] }
  refine ⟨⟨δ, dp, Finset.univ.image ask, fun f hf ha => ?_⟩⟩
  let v : J := ⟨fun x => ⟨⌊f x/δ⌋₊, Nat.lt_succ_of_le (Nat.floor_mono <|
    div_le_div_of_nonneg_right (hf x).2 dp.le)⟩,
    fun _ _ h => Nat.floor_mono (div_le_div_of_nonneg_right (ha h) dp.le)⟩
  have high x : ((v.1 x).val : ℝ) * δ ≤ f x :=
    (le_div_iff₀ dp).mp (Nat.floor_le (div_nonneg (hf x).1 dp.le))
  have low x : f x ≤ (((v.1 x).val : ℝ)+1) * δ :=
    (div_le_iff₀ dp).mp (Nat.lt_floor_add_one _).le
  refine ⟨ask v, Finset.mem_image_of_mem ask (Finset.mem_univ v), ?_, ?_⟩
  · intro x
    dsimp only [ask]
    rw [mul_div_cancel₀ _ ηp.ne']
    unfold make
    linarith [low (q.press x),
      mul_nonneg dp.le (Nat.cast_nonneg (α := ℝ) (n (q.press x)).card)]
  · intro x y
    dsimp only [ask]
    rw [← sub_div, mul_div_cancel₀ _ ηp.ne']
    generalize q.press x = a, q.press y = b
    intro lt
    have c : ((n b).card : ℝ)+1 ≤ (n a).card := by
      exact_mod_cast Finset.card_lt_card
        ⟨sub lt.le, fun g => lt.not_ge (Finset.mem_filter.mp (g (show a ∈ n a by simp [n]))).2⟩
    unfold make
    linarith [low a, high b, mul_le_mul_of_nonneg_right c dp.le]

end Keys

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
