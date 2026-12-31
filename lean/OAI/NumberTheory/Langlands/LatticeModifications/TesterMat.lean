module

public import OAI.NumberTheory.Langlands.LatticeModifications.TesterCar
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Calculus of raw matrices

Paper 4. Elementary entry manipulations and categorical laws. Also bundle as
additive category `pktAc` (not required to use the rest of the API).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

section onlyAt

variable {ι : Type} {β : ι → Type} [∀ i, Zero (β i)]

@[simp] theorem onlyAt_same (i : ι) (b : β i) : onlyAt i b i = b := by
  simp [onlyAt]

theorem onlyAt_ne (i : ι) (b : β i) {j : ι} (h : i ≠ j) : onlyAt i b j = 0 := by
  simp [onlyAt, h]

/-- Elimination for a delta-function summation, or more generally for the sum of a
function supported in a singleton. -/
theorem sum_only [Fintype ι] {M : Type*} [AddCommMonoid M] (i : ι) {f : ι → M} {m : M}
    (same : f i = m) (other : ∀ j, i ≠ j → f j = 0) : ∑ j, f j = m :=
  (Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ h => other j (Ne.symm h))).trans same

end onlyAt

variable {N C : Ac.{0}} [Tensor N] {G : Type} [AddCommGroup G]
variable {R : Graded N G} {F : AF N C} {A : Active F} {x y z : Atom N G}
variable {p q r s : Pkt N G}

/-- An additive function respects sums. -/
theorem apply_sum_additive {M N : Type*} [AddCommGroup M] [AddCommGroup N] (f : M → N)
    (h : ∀ a b, f (a + b) = f a + f b) {ι : Type*} (s : Finset ι) (x : ι → M) :
    f (∑ i ∈ s, x i) = ∑ i ∈ s, f (x i) :=
  map_sum (⟨⟨f, add_left_cancel ((h 0 0).symm.trans (by simp))⟩, h⟩ : M →+ N) x s

variable {ι : Type*}

theorem Ent.sum_seq (t : Finset ι) (f : ι → Ent R A x y) (g : Ent R A y z) :
    Ent.seq (∑ i ∈ t, f i) g = ∑ i ∈ t, (f i).seq g :=
  apply_sum_additive (Ent.seq · g) (fun _ _ => Ent.add_seq ..) t f

theorem Ent.seq_sum (f : Ent R A x y) (t : Finset ι) (g : ι → Ent R A y z) :
    f.seq (∑ i ∈ t, g i) = ∑ i ∈ t, f.seq (g i) :=
  apply_sum_additive f.seq (Ent.seq_add _) t g

namespace Mat

theorem ext {f g : Mat R A p q} (h : ∀ i j, f.at i j = g.at i j) : f = g :=
  funext fun i => funext (h i)

theorem add_at (f g : Mat R A p q) (i j) :
    (f + g).at i j = f.at i j + g.at i j := rfl

@[simp] theorem zero_at (i j) : (0 : Mat R A p q).at i j = 0 := rfl

theorem sum_at (t : Finset ι) (f : ι → Mat R A p q) (i j) :
    (∑ n ∈ t, f n).at i j = ∑ n ∈ t, (f n).at i j :=
  apply_sum_additive (Mat.at · i j) (fun _ _ => rfl) t f

theorem seq_at (f : Mat R A p q) (g : Mat R A q r) (i k) :
    (f.seq g).at i k = ∑ j, (f.at i j).seq (g.at j k) := rfl

section rows

variable (φ : p.idx → q.idx) (f : ∀ i, Ent R A (p.term i) (q.term (φ i)))

theorem rows_same (i) : (rows φ f).at i (φ i) = f i := by
  simp [Mat.at, rows]

theorem rows_ne {i j} (h : φ i ≠ j) : (rows φ f).at i j = 0 := by
  simp [Mat.at, rows, onlyAt_ne _ _ h]

theorem rows_seq_at (g : Mat R A q r) (i k) :
    ((rows φ f).seq g).at i k = (f i).seq (g.at (φ i) k) := by
  rw [seq_at]
  apply sum_only (φ i)
  · rw [rows_same]
  · intro j h
    rw [rows_ne _ _ h, Ent.zero_seq]

theorem eq_rows (k : Mat R A p q) (same : ∀ i, k.at i (φ i) = f i)
    (other : ∀ i j, φ i ≠ j → k.at i j = 0) : k = rows φ f := by
  apply ext
  intro i j
  by_cases h : φ i = j
  · subst j; rw [same, rows_same]
  · rw [other _ _ h, rows_ne φ _ h]

theorem rows_seq_rows (ψ : q.idx → r.idx) (g : ∀ j, Ent R A (q.term j) (r.term (ψ j))) :
    (rows φ f).seq (rows ψ g) = rows (fun i => ψ (φ i)) (fun i => (f i).seq (g (φ i))) := by
  apply eq_rows
  · intro i; rw [rows_seq_at, rows_same]
  · intro i k h; rw [rows_seq_at, rows_ne ψ _ h, Ent.seq_zero]

end rows

section cols

variable (φ : q.idx → p.idx) (f : ∀ j, Ent R A (p.term (φ j)) (q.term j))

theorem cols_same (j) : (cols φ f).at (φ j) j = f j := by
  simp [Mat.at, cols]

theorem cols_ne {i j} (h : φ j ≠ i) : (cols φ f).at i j = 0 := by
  simp [Mat.at, cols, onlyAt_ne _ _ h]

theorem seq_cols_at (g : Mat R A r p) (k j) :
    (g.seq (cols φ f)).at k j = (g.at k (φ j)).seq (f j) := by
  rw [seq_at]
  apply sum_only (φ j)
  · rw [cols_same]
  · intro i h
    rw [cols_ne φ _ h, Ent.seq_zero]

theorem eq_cols (k : Mat R A p q) (same : ∀ j, k.at (φ j) j = f j)
    (other : ∀ i j, φ j ≠ i → k.at i j = 0) : k = cols φ f := by
  apply ext
  intro i j
  by_cases h : φ j = i
  · subst i; rw [same, cols_same]
  · rw [other _ _ h, cols_ne φ _ h]

theorem cols_seq_cols (ψ : r.idx → q.idx) (g : ∀ k, Ent R A (q.term (ψ k)) (r.term k)) :
    (cols φ f).seq (cols ψ g) = cols (fun k => φ (ψ k)) (fun k => (f (ψ k)).seq (g k)) := by
  apply eq_cols
  · intro k; rw [seq_cols_at, cols_same]
  · intro i k h; rw [seq_cols_at, cols_ne φ _ h, Ent.zero_seq]

end cols

section id

variable (R A p)

@[simp] theorem id_same (i) :
    (id R A p).at i i = Ent.id R A _ :=
  rows_same (fun i => i) (fun _ => Ent.id _ _ _) i

theorem id_ne {i j} (h : i ≠ j) : (id R A p).at i j = 0 := by
  unfold id
  apply rows_ne
  exact h

theorem id_eq_cols : id R A p = cols (fun i => i) (fun _ => Ent.id _ _ _) :=
  eq_cols _ _ _ (id_same _ _ _) (fun _ _ h => id_ne _ _ _ (Ne.symm h))

end id

theorem eq_id (k : Mat R A p p) (same : ∀ i, k.at i i = Ent.id R A _)
    (other : ∀ i j, i ≠ j → k.at i j = 0) : k = id R A p :=
  eq_rows _ _ k same other

@[simp] theorem id_seq (f : Mat R A p q) : (id R A p).seq f = f := by
  apply ext
  intro i j
  rw [id, rows_seq_at, Ent.id_seq]

@[simp] theorem seq_id (f : Mat R A p q) : f.seq (id R A q) = f := by
  apply ext
  intro i j
  rw [id_eq_cols, seq_cols_at, Ent.seq_id]

@[simp] theorem seq_assoc (f : Mat R A p q) (g : Mat R A q r) (h : Mat R A r s) :
    (f.seq g).seq h = f.seq (g.seq h) := by
  apply ext
  intro i j
  simp only [seq_at, Ent.sum_seq, Ent.seq_sum, Ent.seq_assoc]
  rw [Finset.sum_comm]

theorem add_seq (f f' : Mat R A p q) (g : Mat R A q r) :
    (f + f').seq g = f.seq g + f'.seq g := by
  apply ext
  intro i j
  simp only [seq_at, add_at, Ent.add_seq, Finset.sum_add_distrib]

theorem seq_add (f : Mat R A p q) (g g' : Mat R A q r) :
    f.seq (g + g') = f.seq g + f.seq g' := by
  apply ext
  intro i j
  simp only [seq_at, add_at, Ent.seq_add, Finset.sum_add_distrib]

@[simp] theorem zero_seq (p) (g : Mat R A q r) :
    (0 : Mat R A p q).seq g = 0 :=
  add_left_cancel ((add_seq 0 0 g).symm.trans (by simp))

@[simp] theorem seq_zero (f : Mat R A p q) (r) :
    f.seq (0 : Mat R A q r) = 0 :=
  add_left_cancel ((seq_add f 0 0).symm.trans (by simp))

theorem sum_seq (t : Finset ι) (f : ι → Mat R A p q) (g : Mat R A q r) :
    (∑ n ∈ t, f n).seq g = ∑ n ∈ t, (f n).seq g :=
  apply_sum_additive (seq · g) (fun _ _ => add_seq ..) t f

theorem seq_sum (f : Mat R A p q) (t : Finset ι) (g : ι → Mat R A q r) :
    f.seq (∑ n ∈ t, g n) = ∑ n ∈ t, f.seq (g n) :=
  apply_sum_additive f.seq (seq_add f) t g

section plus

variable (R A p q)

def inl : Mat R A p (p.plus q) :=
  rows Sum.inl (fun _ => Ent.id _ _ _)

def inr : Mat R A q (p.plus q) :=
  rows Sum.inr (fun _ => Ent.id _ _ _)

def fst : Mat R A (p.plus q) p :=
  cols Sum.inl (fun _ => Ent.id _ _ _)

def snd : Mat R A (p.plus q) q :=
  cols Sum.inr (fun _ => Ent.id _ _ _)

variable {R A p q}

theorem inl_seq_at (f : Mat R A (p.plus q) r) (i j) :
    ((inl R A p q).seq f).at i j = f.at (.inl i) j := by
  rw [inl, rows_seq_at, Ent.id_seq]

theorem inr_seq_at (f : Mat R A (p.plus q) r) (i j) :
    ((inr R A p q).seq f).at i j = f.at (.inr i) j := by
  rw [inr, rows_seq_at, Ent.id_seq]

theorem plus_ext (f g : Mat R A (p.plus q) r)
    (l : (inl R A p q).seq f = (inl R A p q).seq g)
    (r : (inr R A p q).seq f = (inr R A p q).seq g) : f = g := by
  apply ext
  rintro (i|i) j
  · rw [← inl_seq_at, ← inl_seq_at, l]
  · rw [← inr_seq_at, ← inr_seq_at, r]

variable (R A p q)

@[simp] theorem inl_fst : (inl R A p q).seq (fst R A p q) = id R A p := by
  apply eq_id
  · intro i
    rw [inl_seq_at, fst, cols_same]
    rfl
  · intro i j h
    rw [inl_seq_at, fst]
    exact cols_ne _ _ (fun e => h (Sum.inl.inj e.symm))

@[simp] theorem inr_snd : (inr R A p q).seq (snd R A p q) = id R A q := by
  apply eq_id
  · intro i
    rw [inr_seq_at, snd, cols_same]
    rfl
  · intro i j h
    rw [inr_seq_at, snd]
    exact cols_ne _ _ (fun e => h (Sum.inr.inj e.symm))

@[simp] theorem inl_snd : (inl R A p q).seq (snd R A p q) = 0 := by
  apply ext
  intro i j
  rw [inl_seq_at, snd, zero_at]
  exact cols_ne _ _ (by simp)

@[simp] theorem inr_fst : (inr R A p q).seq (fst R A p q) = 0 := by
  apply ext
  intro i j
  rw [inr_seq_at, fst, zero_at]
  exact cols_ne _ _ (by simp)

theorem plus_total :
    (fst R A p q).seq (inl R A p q) + (snd R A p q).seq (inr R A p q) =
    id R A (p.plus q) := by
  apply plus_ext <;> simp [seq_add, ← seq_assoc]

end plus

end Mat

/-- Additive category of packets. Also see `TesterMat` standalone API. -/
def pktAc (R : Graded N G) (A : Active F) : Ac where
  Carrier := Pkt N G
  Hom := Mat R A
  id := Mat.id R A
  seq := Mat.seq
  id_seq := Mat.id_seq
  seq_id := Mat.seq_id
  seq_assoc := Mat.seq_assoc
  add_seq := Mat.add_seq
  seq_add := Mat.seq_add
  zero := .zero N G
  id_zero := Mat.ext fun i => Empty.elim i
  plus := Pkt.plus
  fst := Mat.fst R A _ _
  snd := Mat.snd R A _ _
  inl := Mat.inl R A _ _
  inr := Mat.inr R A _ _
  inl_fst := Mat.inl_fst R A
  inl_snd := Mat.inl_snd R A
  inr_fst := Mat.inr_fst R A
  inr_snd := Mat.inr_snd R A
  total := Mat.plus_total R A

end OAI.NumberTheory.Langlands.LatticeModifications
