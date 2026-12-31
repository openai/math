module

public import OAI.NumberTheory.Langlands.Search.Tile.MeshIndex
public import Mathlib.Data.Set.Card

/-!
# Rectangles and column-closed sets of squares

In the geometry at a given axis we use **dots**, i.e., labeled squares. We maintain
a lower set (in each column of each label, an initial age segment). This is built
from stamps: rectangles of squares, taking all ages up to a given height.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Search.Tile

variable {g n : ℕ} {a : Ax g}

/-- Labeled square. -/
abbrev Dot (g n : ℕ) (a : Ax g) := Lab g n a × Square g n a

/-- Column-closed. -/
def Down (S : Set (Dot g n a)) : Prop :=
  ∀ ⦃ℓ x y z⦄, y ≤ z → (ℓ, x, z) ∈ S → (ℓ, x, y) ∈ S

variable {S S' : Set (Dot g n a)} {q : Dot g n a}

/-- Square ready to add next. -/
structure Ready (S : Set (Dot g n a)) (q : Dot g n a) : Prop where
  down : Down S
  notMem : q ∉ S
  earlier {y} : y < q.2.2 → (q.1, q.2.1, y) ∈ S

lemma Ready.insert (h : Ready S q) : Down (insert q S) := by
  rintro ℓ x y z hyz (e|hS)
  · subst q
    rcases hyz.eq_or_lt with rfl|hlt
    · exact Or.inl rfl
    exact Or.inr (h.earlier hlt)
  · exact Or.inr (h.down hyz hS)

lemma down_empty : Down (∅ : Set (Dot g n a)) := fun _ _ _ _ _ h => h.elim


lemma Down.union (h : Down S) (h' : Down S') : Down (S ∪ S') :=
  fun _ _ _ _ hyz => Or.imp (h hyz) (h' hyz)

lemma down_iUnion {ι : Sort*} {s : ι → Set (Dot g n a)} (h : ∀ i, Down (s i)) :
    Down (⋃ i, s i) := by
  intro ℓ x y z hyz hz
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
  exact Set.mem_iUnion.mpr ⟨i, h i hyz hi⟩

lemma Down.next (h : Down S) (h' : Down S') (hne : (S' \ S).Nonempty) :
    ∃ q ∈ S', Ready S q := by
  obtain ⟨q, ⟨hqr, hqs⟩, hm⟩ :=
    Set.exists_min_image (S' \ S) (fun q => q.2.2) (Set.toFinite _) hne
  refine ⟨q, hqr, h, hqs, ?_⟩
  intro y hy
  by_contra he
  exact hy.not_ge (hm _ ⟨h' hy.le hqr, he⟩)

/-- Age-prefix rectangle (mesh indices). -/
structure Stamp (g n : ℕ) (a : Ax g) where
  left : ℕ
  right : ℕ
  height : ℕ

namespace Stamp

variable (s : Stamp g n a)

structure OK : Prop where
  lt : s.left < s.right
  right : s.right ≤ cols g n a
  top : s.height ≤ M g n

def squares : Set (Square g n a) :=
  (strip (cols g n a) s.left s.right : Set _) ×ˢ (strip (M g n) 0 s.height : Set _)

def dots (ℓ : Lab g n a) : Set (Dot g n a) := {ℓ} ×ˢ s.squares


lemma mem_squares {u : Square g n a} :
    u ∈ s.squares ↔ (s.left ≤ u.1.val ∧ u.1.val < s.right) ∧ u.2.val < s.height := by
  simp [squares]

lemma squares_down {x y z} (hyz : y ≤ z)
    (hz : (x, z) ∈ s.squares) : (x, y) ∈ s.squares := by
  obtain ⟨hc, hz'⟩ := s.mem_squares.mp hz
  exact s.mem_squares.mpr ⟨hc, (Fin.le_def.mp hyz).trans_lt hz'⟩

@[simp] lemma mem_dots {ℓ : Lab g n a} :
    q ∈ s.dots ℓ ↔ q.1 = ℓ ∧ q.2 ∈ s.squares := Iff.rfl

lemma down (ℓ) : Down (s.dots ℓ) := by
  rintro _ _ _ _ hyz ⟨he, hz⟩
  exact ⟨he, s.squares_down hyz hz⟩

lemma card_squares (h : s.OK) :
    s.squares.ncard = (s.right - s.left) * s.height := by
  rw [squares, Set.ncard_prod, Set.ncard_coe_finset, Set.ncard_coe_finset,
    strip_card h.right, strip_card h.top, Nat.sub_zero]

lemma card_dots (ℓ) : (s.dots ℓ).ncard = s.squares.ncard := by
  rw [dots, Set.ncard_prod, Set.ncard_singleton, one_mul]

lemma empty_squares (h : s.height = 0) : s.squares = ∅ := by
  ext u
  simp [mem_squares, h]

lemma empty_dots (h : s.height = 0) (ℓ) : s.dots ℓ = ∅ := by
  rw [dots, s.empty_squares h, Set.prod_empty]


lemma OK.one_col {i : Fin g} {t : Stamp g n i.succ} (h : t.OK) :
    t.left = 0 ∧ t.right = 1 := by
  have := h.lt
  have : t.right ≤ 1 := h.right
  omega

def row (y : ℕ) : Stamp g n a := ⟨0, cols g n a, y⟩

def full : Stamp g n a := row (M g n)

def stripe (x : Col g n a) (y : ℕ) : Stamp g n a := ⟨x, x + 1, y⟩

lemma row_ok {y} (h : y ≤ M g n) : (row y : Stamp g n a).OK :=
  ⟨cols_pos .., le_rfl, h⟩

lemma full_ok : (full : Stamp g n a).OK := row_ok le_rfl

lemma stripe_ok (x : Col g n a) {y} (h : y ≤ M g n) : (stripe x y).OK :=
  ⟨Nat.lt_succ_self _, x.isLt, h⟩

@[simp] lemma mem_row {u : Square g n a} {y} :
    u ∈ (row y).squares ↔ u.2.val < y := by
  rw [mem_squares, and_iff_right]
  · rfl
  exact ⟨Nat.zero_le _, u.1.isLt⟩

@[simp] lemma full_squares : (full : Stamp g n a).squares = Set.univ := by
  ext u
  rw [full, mem_row]
  exact iff_of_true u.2.isLt trivial


@[simp] lemma mem_stripe {u : Square g n a} {x y} :
    u ∈ (stripe x y).squares ↔ u.1 = x ∧ u.2.val < y := by
  rw [mem_squares, stripe]
  dsimp
  rw [Fin.ext_iff]
  omega

lemma split {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (y) (ℓ : Lab g n a) :
    (mk i k y).dots ℓ = (mk i j y).dots ℓ ∪ (mk j k y).dots ℓ := by
  ext q
  simp only [mem_dots, mem_squares, Set.mem_union, ← and_or_left, ← or_and_right]
  have : (i ≤ q.2.1.val ∧ q.2.1.val < j ∨ j ≤ q.2.1.val ∧ q.2.1.val < k) ↔
      i ≤ q.2.1.val ∧ q.2.1.val < k := by omega
  rw [this]

end Stamp
end OAI.NumberTheory.Langlands.Search.Tile
