module

public import Mathlib.Tactic.Simps.Basic
public import Mathlib.Data.Nat.Basic

/-!
# Word paths

A path along a word with edge relations. Used in Papers 4 and 5 for
chains of lattice modifications. We store endpoints explicitly for
definitional equalities e.g. in concatenation. Vertices are indexed by
`ℕ`, the path waiting at its target.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {S X : Type}

/-- A path along a word `w`, with edges satisfying the given relations. -/
structure Path (R : S → X → X → Prop) (w : List S) where
  src : X
  tgt : X
  v : ℕ → X
  v_zero : v 0 = src
  v_last (i : ℕ) : w.length ≤ i → v i = tgt
  edge (i : ℕ) (h : i < w.length) : R w[i] (v i) (v (i+1))

namespace Path

variable {R : S → X → X → Prop} {w : List S}

attribute [simp] v_zero

@[simp] lemma v_length (p : Path R w) : p.v w.length = p.tgt := p.v_last _ (Nat.le_refl _)

@[ext]
lemma ext {p q : Path R w} (h : ∀ i, p.v i = q.v i) : p = q := by
  have h₁ : p.src = q.src := by simpa using h 0
  have h₂ : p.tgt = q.tgt := by simpa using h w.length
  have h₃ := funext h
  cases p; cases q; cases h₁; cases h₂; cases h₃; rfl

lemma ext_of_le {p q : Path R w} (h : ∀ i ≤ w.length, p.v i = q.v i) : p = q := by
  ext i
  rcases Nat.le_total i w.length with hi | hi
  · exact h i hi
  rw [v_last _ _ hi, v_last _ _ hi]
  simpa using h _ (Nat.le_refl _)

/-- Map a path by a relation-preserving function. -/
@[simps]
def map {Y : Type} {R' : S → Y → Y → Prop} (p : Path R w) (f : X → Y)
    (h : ∀ s x y, R s x y → R' s (f x) (f y)) :
    Path R' w where
  src := f p.src
  tgt := f p.tgt
  v i := f (p.v i)
  v_zero := congrArg f p.v_zero
  v_last i hi := congrArg f (p.v_last i hi)
  edge i hi := h _ _ _ (p.edge i hi)

/-- As map, also relabelling the word. -/
@[simps]
def relabel {S' Y : Type} {R' : S' → Y → Y → Prop} (p : Path R w) (g : S → S') (f : X → Y)
    (h : ∀ s x y, R s x y → R' (g s) (f x) (f y)) :
    Path R' (w.map g) where
  src := f p.src
  tgt := f p.tgt
  v i := f (p.v i)
  v_zero := congrArg f p.v_zero
  v_last i hi := congrArg f (p.v_last i (by simpa using hi))
  edge i hi := by rw [List.getElem_map]; exact h _ _ _ (p.edge i _)

/-- Transport across word equality. -/
@[simps]
def cast (p : Path R w) {w' : List S} (h : w = w') : Path R w' where
  src := p.src
  tgt := p.tgt
  v := p.v
  v_zero := p.v_zero
  v_last := by cases h; exact p.v_last
  edge := by cases h; exact p.edge

/-- Empty path. -/
@[simps] def nil (R : S → X → X → Prop) (x : X) : Path R [] :=
  ⟨x, x, fun _ ↦ x, rfl, fun _ _ ↦ rfl, by simp⟩

lemma tgt_nil (p : Path R []) : p.tgt = p.src :=
  (p.v_length).symm.trans p.v_zero

lemma eq_nil (p : Path R []) : p = nil R p.src := by
  ext i
  rw [v_last p _ (by simp), tgt_nil, nil_v]

variable {s : S}

/-- One-edge path. -/
@[simps] def single (s : S) (x y : X) (h : R s x y) : Path R [s] where
  src := x
  tgt := y
  v i := if i = 0 then x else y
  v_zero := ite_eq_left rfl
  v_last i hi := ite_eq_right (by simp at hi; omega)
  edge i hi := by have : i = 0 := by simpa using hi
                  subst i; exact h

lemma edge_single (p : Path R [s]) : R s p.src p.tgt := by
  rw [← v_zero, ← v_length]
  exact p.edge 0 (by simp)

lemma eq_single (p : Path R [s]) : p = single s p.src p.tgt p.edge_single := by
  ext i
  cases i
  · simp
  · rw [v_last p _ (by simp)]
    simp

variable {u : List S}

/-- Left part. -/
@[simps]
def left (p : Path R (w ++ u)) : Path R w where
  src := p.src
  tgt := p.v w.length
  v i := p.v (min i w.length)
  v_zero := by simp
  v_last i hi := by rw [min_eq_right hi]
  edge i hi := by
    rw [min_eq_left (Nat.le_of_lt hi), min_eq_left hi]

    have h := p.edge i (by simp; omega)
    rwa [List.getElem_append_left hi] at h

/-- Right part. -/
@[simps]
def right (p : Path R (w ++ u)) : Path R u where
  src := p.v w.length
  tgt := p.tgt
  v i := p.v (w.length + i)
  v_zero := rfl
  v_last i hi := p.v_last _ (by simpa)
  edge i hi := by
    have h := p.edge (w.length + i) (by simpa)
    simpa [Nat.add_assoc, List.getElem_append_right] using h

/-- Concatenate paths. -/
@[simps src tgt]
def append (p : Path R w) (q : Path R u) (h : p.tgt = q.src) : Path R (w ++ u) where
  src := p.src
  tgt := q.tgt
  v i := if i < w.length then p.v i else q.v (i-w.length)
  v_zero := by
    split
    · exact p.v_zero
    · rename_i hi
      have e := p.v_last 0 (by omega)
      simp [← h, ← e]
  v_last i hi := by
    rw [List.length_append] at hi
    rw [ite_eq_right (by omega), v_last _ _ (by omega)]
  edge i hi := by
    by_cases hw : i < w.length
    · rw [List.getElem_append_left hw, ite_eq_left hw]
      split
      · exact p.edge _ hw
      · have e : i+1 = w.length := by omega
        rw [show i+1-w.length = 0 by omega, v_zero, ← h,
          ← p.v_last (i+1) (by omega)]
        exact p.edge _ hw
    rw [List.getElem_append_right (by omega), ite_eq_right hw, ite_eq_right (by omega),
      show i+1-w.length = i-w.length+1 by omega]
    exact q.edge _ _

section
variable (p : Path R w) (q : Path R u) (h : p.tgt = q.src)

lemma append_v (i : ℕ) :
    (p.append q h).v i = if i < w.length then p.v i else q.v (i - w.length) := rfl

lemma append_v_left {i : ℕ} (hi : i ≤ w.length) : (p.append q h).v i = p.v i := by
  rw [append_v]
  rcases Nat.lt_or_eq_of_le hi with hi | rfl
  · exact ite_eq_left hi
  simp [h]

@[simp] lemma append_v_right (i : ℕ) : (p.append q h).v (w.length+i) = q.v i := by
  rw [append_v, ite_eq_right (by omega)]; simp

@[simp] lemma left_append : (p.append q h).left = p := by
  apply ext_of_le
  intro i hi
  rw [left_v, min_eq_left hi, append_v_left _ _ _ hi]

@[simp] lemma right_append : (p.append q h).right = q := by
  ext; simp

set_option backward.isDefEq.respectTransparency.types false in
lemma map_append {Y : Type} {R' : S → Y → Y → Prop} (f : X → Y)
    (hf : ∀ s x y, R s x y → R' s (f x) (f y)) :
    (p.append q h).map f hf = (p.map f hf).append (q.map f hf) (congrArg f h) := by
  ext; simp only [append_v, map_v]; split <;> rfl

end

@[simp] lemma append_left_right (p : Path R (w ++ u)) :
    p.left.append p.right rfl = p := by
  ext i
  erw [append_v, left_v, right_v]
  split
  · rename_i hi; rw [min_eq_left (Nat.le_of_lt hi)]
  · rw [Nat.add_sub_of_le (by omega)]

set_option backward.isDefEq.respectTransparency.types false in
lemma append_assoc {t : List S} (p : Path R w) (q : Path R u) (r : Path R t)
    (h : p.tgt = q.src) (k : q.tgt = r.src) :
    ((p.append q h).append r k).cast (List.append_assoc ..) =
      p.append (q.append r k) h := by
  ext i
  simp only [cast_v, append_v, List.length_append, Nat.sub_sub]
  split <;> (split <;> (try split)) <;> first | rfl | omega

/-- Traverse a path backwards, relabelling the steps. -/
@[simps] def rev {S' : Type} {R' : S' → X → X → Prop}
    (p : Path R w) (g : S → S') (h : ∀ s x y, R s x y → R' (g s) y x) :
    Path R' (w.reverse.map g) where
  src := p.tgt
  tgt := p.src
  v i := p.v (w.length - i)
  v_zero := p.v_length
  v_last i hi := by rw [Nat.sub_eq_zero_of_le (by simpa using hi), v_zero]
  edge i hi := by
    rw [List.getElem_map, List.getElem_reverse]
    apply h
    have hi : i < w.length := by simpa using hi
    rw [show w.length - i = w.length - 1 - i + 1 by omega,
      show w.length - (i+1) = w.length - 1 - i by omega]
    exact p.edge _ _

end Path
end OAI.NumberTheory.Langlands.LatticeModifications
