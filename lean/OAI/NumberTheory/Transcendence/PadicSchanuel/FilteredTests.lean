module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Encoding.PolylogShape

/-!
# Filtered tests for polylogarithm flags

The same polylogarithm flag system is tested at the common and arc specializations.
Each test restricts the coordinates of the system. One test also pairs selected
coordinates, so the rank estimates compare a graph with its domain and image.
These are the ordinary tests in the p-adic Schanuel argument.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel

open PolyAction Matrix

/-- Machine parameters for the measuring argument.

`n` is the number of exponentials, `h` the number of winding
directions, `w` the number of equations. `d` is the degree of the
test polynomials, `R` the jet depth (the jet tests see degrees < R).
-/
structure FilteredTestSystem where
  n : ℕ
  h : ℕ
  w : ℕ
  d : ℕ
  R : ℕ
  sel : Fin h → Fin n
  hd : 0 < d
  hdR : d < R

namespace FilteredTestSystem

variable (r : FilteredTestSystem)

theorem R_pos : 0 < r.R := lt_trans r.hd r.hdR

abbrev Mons := Mon (Fin r.n ⊕ Fin r.n) (r.R - 1)

/-- Scalar slots. See the “Rows” of the Ord note. `g` = N. -/
inductive Tag
  | x (j : r.Mons)
  | i (j : Fin r.w × r.Mons)
  | t (j : Fin r.R)
  | v (j : Fin r.R)
  | b (j : Fin r.R)
  | g (j : r.Mons)
  | q (j : Fin r.w × r.Mons)
  deriving Fintype, DecidableEq

def Tag.extra : r.Tag → Bool
  | .g _ | .q _ => true
  | .x _ | .i _ | .t _ | .v _ | .b _ => false

/-- PolylogEncodingShape of the polylog machine. Outputs indexed by Bool:
`false` = first, `true` = second. -/
abbrev encodingShape : PolylogEncodingShape r.h r.sel where
  S := r.Tag
  O := Bool
  R := r.R
  d := r.d
  D := r.R - r.d
  D_pos := Nat.sub_pos_of_lt r.hdR
  poly_le := (Nat.sub_add_cancel r.hdR.le).le
  index := fun _ => r.R
  index_pos := fun _ => r.R_pos
  index_le := fun _ => le_rfl
  extraS := Tag.extra r

abbrev shape := r.encodingShape.shape

abbrev Wire := r.shape.Wire

abbrev tag (i : r.Tag) : r.Wire := .inr (.inl i)

abbrev pin (i : r.shape.Pin) : r.Wire := .inr (.inr i)

lemma grade_tag (i) : r.shape.grade (r.tag i) = 0 := Nat.sub_self _

lemma grade_pin (i) : r.shape.grade (r.pin i) = r.d - i.val.degree := by
  change r.R - (r.R - r.d + _) = _
  rw [← Nat.sub_sub, Nat.sub_sub_self r.hdR.le]

/-- Partition of wires, useful for describing tests. `Pc` and
`Ph` together are the polynomial wires, constant & higher. -/
inductive Shade
  | X | I | T | V | B | N | Q | Pc | Ph | Out
  deriving DecidableEq

def Tag.shade : r.Tag → Shade
  | .x _ => .X
  | .i _ => .I
  | .t _ => .T
  | .v _ => .V
  | .b _ => .B
  | .g _ => .N
  | .q _ => .Q

def shade : r.Wire → Shade
  | .inl _ => .Out
  | .inr (.inl t) => Tag.shade r t
  | .inr (.inr j) => if j = 0 then .Pc else .Ph

lemma shade_pin (j) : r.shade (r.pin j) = if j = 0 then .Pc else .Ph := rfl
lemma shade_tag (t) : r.shade (r.tag t) = Tag.shade r t := rfl

inductive Test
  | PI | VB | XTVout | Pc | XTV | I | V | B | Top
  | G | VQ | PcTN
  deriving DecidableEq

/-- ArithmeticArcs vs common measurement. -/
def Test.arc : Test → Bool
  | .PI | .VB | .XTVout | .Pc | .XTV | .I | .V | .B | .Top => false
  | .G | .VQ | .PcTN => true

/-- Shades of the free wires for a test. -/
def Test.picks (t : Test) (s : Shade) : Bool :=
  match t with
  | .PI => s == .Pc || s == .Ph || s == .I
  | .VB => s == .V || s == .B
  | .XTVout => s == .X || s == .T || s == .V || s == .Out
  | .Pc => s == .Pc
  | .XTV => s == .X || s == .T || s == .V
  | .I => s == .I
  | .V => s == .V
  | .B => s == .B
  | .Top => true
  | .G => s == .Ph || s == .X || s == .I || s == .B
  | .VQ => s == .V || s == .Q
  | .PcTN => s == .Pc || s == .T || s == .N

/-- Keys (free wires) for a test. -/
def allowed (t : Test) (i : r.Wire) : Bool :=
  t.picks (r.shade i)

abbrev Keys (t : Test) := {i // r.allowed t i}

/-- Shades of arc-only extra scalar slots. -/
def Shade.extra (s : Shade) : Bool :=
  s == .N || s == .Q

lemma extra_eq (i) :
    (r.shade (.inr i)).extra = r.encodingShape.extra i := by
  rcases i with t | j
  · cases t <;> rfl
  · rw [shade_pin, PolylogEncodingShape.extra_inr]
    split <;> rfl

/-- For the extras, the corresponding original wire.
Identity elsewhere. -/
def Tag.parent : r.Tag → r.Tag
  | .g j => .x j
  | .q j => .i j
  | s => s

def Shade.parent : Shade → Shade
  | .N => .X
  | .Q => .I
  | s => s

def parent : r.Wire → r.Wire
  | .inl i => .inl i
  | .inr (.inl t) => r.tag (Tag.parent r t)
  | .inr (.inr j) => r.pin j

lemma shade_parent (i) : r.shade (r.parent i) = (r.shade i).parent := by
  rcases i with o | (t | j)
  · rfl
  · cases t <;> rfl
  · rw [parent, shade_pin]
    split <;> rfl

lemma grade_parent (i) : r.shape.grade (r.parent i) = r.shape.grade i := by
  rcases i with o | (t | j) <;> rfl

/-- For the graph test we include reflections: the extras are the
negatives of the values of their respective parents. -/
def Test.links (t : Test) (s : Shade) : Bool :=
  t == .G && s.extra

theorem Test.picks_of_links {t : Test} {s : Shade} (h : t.links s) :
    t.picks s.parent = true ∧ t.picks s = false := by
  simp only [links, Shade.extra, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h
  rcases h with ⟨rfl, rfl|rfl⟩ <;> exact ⟨rfl, rfl⟩

theorem allowed_parent {t : Test} {i : r.Wire}
    (h : t.links (r.shade i)) : r.allowed t (r.parent i) := by
  rw [allowed, shade_parent]
  exact (Test.picks_of_links h).1

theorem no_link {t : Test} {i : r.Wire}
    (h : r.allowed t i) : t.links (r.shade i) = false := by
  apply Bool.eq_false_iff.mpr
  intro hh
  simp only [allowed, (Test.picks_of_links hh).2, Bool.false_eq_true] at h

variable (t : Test)

/-- Test matrix: the wires as functions of the free keys. -/
def mat (A : Type*) [Ring A] : Matrix r.Wire (r.Keys t) A :=
  of fun i j =>
    if t.links (r.shade i) then
      if r.parent i = j.val then -1 else 0
    else if i = j.val then 1 else 0

section Mat
variable {A B : Type*} [Ring A] [Ring B]

lemma mat_map (f : A →+* B) : (r.mat t A).map f = r.mat t B := by
  ext
  simp [mat, apply_ite f]

lemma mat_grade {i j} (h : r.mat t A i j ≠ 0) :
    r.shape.grade i = r.shape.grade j.val := by
  simp only [mat, of_apply] at h
  split_ifs at h with _ h₁ h₂
  · rw [← h₁, grade_parent]
  · contradiction
  · rw [h₂]
  · contradiction

lemma row_project (i j : r.Keys t) :
    r.mat t A i.val j = if i = j then 1 else 0 := by
  simp [mat, r.no_link i.property, Subtype.val_inj]

lemma row_link {i} (h : t.links (r.shade i)) (j) :
    r.mat t A i j = -r.mat t A (r.parent i) j := by
  simp [mat, h, r.no_link (r.allowed_parent h)]
  split
  · rfl
  · rw [neg_zero]

lemma row_zero {i} (h : ¬ r.allowed t i)
    (h' : ¬ t.links (r.shade i)) (j) :
    r.mat t A i j = 0 := by
  have : i ≠ j.val := fun e => h (e.symm ▸ j.property)
  simp [mat, h', this]

variable (x : r.Keys t → A)

lemma read_project (i : r.Keys t) :
    (r.mat t A *ᵥ x) i.val = x i := by
  simp [mulVec, dotProduct, row_project]

lemma read_link {i} (h : t.links (r.shade i)) :
    (r.mat t A *ᵥ x) i = -(r.mat t A *ᵥ x) (r.parent i) := by
  simp [mulVec, dotProduct, row_link r t h]

lemma read_zero {i} (h : ¬ r.allowed t i)
    (h' : ¬ t.links (r.shade i)) :
    (r.mat t A *ᵥ x) i = 0 := by
  simp [mulVec, dotProduct, row_zero r t h h']

end Mat

/-- The allowed submodule of wire values. -/
def seat (A : Type*) [CommRing A] : Submodule A (r.Wire → A) :=
  (r.mat t A).mulVecLin.range

variable {A : Type*} [CommRing A]

theorem mem_seat (x : r.Wire → A) : x ∈ r.seat t A ↔
    ∀ i, ¬ r.allowed t i →
      x i = if t.links (r.shade i) then -x (r.parent i) else 0 := by
  change (∃ y, r.mat t A *ᵥ y = x) ↔ _
  constructor
  · rintro ⟨y, rfl⟩ i hi
    split
    · exact r.read_link t y ‹_›
    · exact r.read_zero t y hi ‹_›
  · intro h
    let y : r.Keys t → A := fun j => x j.val
    have hyp i (hi : r.allowed t i) :
        (r.mat t A *ᵥ y) i = x i := r.read_project t y ⟨i, hi⟩
    refine ⟨y, funext fun i => ?_⟩
    by_cases hi : r.allowed t i
    · exact hyp i hi
    · rw [h i hi]
      split
      · rw [r.read_link t y ‹_›, hyp _ (r.allowed_parent ‹_›)]
      · exact r.read_zero t y hi ‹_›

theorem mem_seat_simple (ht : t ≠ .G) (x : r.Wire → A) :
    x ∈ r.seat t A ↔ ∀ i, ¬ r.allowed t i → x i = 0 := by
  simp [mem_seat, Test.links, ht]

/-- Numerical interface to the Endgame. `m` is measured size,
arc or common according to the test.

LHS: how much the length increases on adding the full polynomial
slot to I.
RHS: `#Pin` times a bound for how much deleting just a single
evaluation can cost. This second bound involves length comparisons
on a whole chain of merge steps. -/
def Feasible (m : Test → ℝ) : Prop :=
  m .PI - m .I ≤ Fintype.card r.shape.Pin *
    (m .Top + m .B + m .V + m .Pc + m .XTV -
      m .G - m .VB - m .VQ - m .PcTN - m .XTVout)

end FilteredTestSystem
end OAI.NumberTheory.Transcendence.PadicSchanuel
