module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.Hom.Bounded
import Mathlib.Tactic.Linarith

/-!
# A bi-infinite lattice path along a pair

Let successive pairs of degree-preserving translations on a lattice be
given, compatible in the sense that their composites commute between any two
successive steps. Each pair gives an operator (apply pair and join) with a
right adjoint. At each edge the forward degree gain of this operator equals
the backward degree loss for the adjoint at the corresponding translate.
These displacements decrease along iterations of the operator to the right
and likewise along iterations of its adjoint to the left.

Starting at a lattice with small displacement therefore yields a whole path
along the pair with small degree increments. Joining two such paths gives
another with the error added.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

variable {L : Type*} [Lattice L]

/-- Bi-infinite sequence of commuting consecutive pairs. -/
structure PairLine (d : L → ℝ) where
  l : ℤ → L ≃o L
  r : ℤ → L ≃o L
  commute (i x) : l (i+1) (r i x) = r (i+1) (l i x)
  deg_l (i x) : d (l i x) = d x
  deg_r (i x) : d (r i x) = d x

namespace PairLine

variable {d : L → ℝ} (p : PairLine d)

def up (i : ℤ) (x : L) := p.l i x ⊔ p.r i x

def down (i : ℤ) (x : L) := (p.l i).symm x ⊓ (p.r i).symm x

def gain (i : ℤ) (x : L) := d (p.up i x) - d x

lemma up_le (i : ℤ) {x y} : p.up i x ≤ y ↔ x ≤ p.down i y := by
  simp only [up, down, sup_le_iff, le_inf_iff, OrderIso.le_symm_apply]

def Path (x : ℤ → L) : Prop :=
  ∀ i, p.up i (x i) ≤ x (i+1)

/-- Every path step has degree increment at most c. -/
structure Tight (c : ℝ) (x : ℤ → L) : Prop where
  path : p.Path x
  bound (i : ℤ) : d (x (i+1)) - d (x i) ≤ c

def walk (x : L) (i : ℤ) : L :=
  i.inductionOn' 0 x (fun j _ => p.up j) (fun j _ => p.down (j-1))

lemma walk_zero (x) : p.walk x 0 = x := Int.inductionOn'_self

lemma walk_pos {i} (hi : 0 ≤ i) (x) :
    p.walk x (i+1) = p.up i (p.walk x i) := by
  simp [walk, Int.inductionOn'_add_one hi]

lemma walk_neg {i} (hi : i < 0) (x) :
    p.walk x i = p.down i (p.walk x (i+1)) := by
  have h : i + 1 ≤ 0 := by omega
  nth_rw 1 [← add_sub_cancel_right i 1]
  unfold walk
  rw [Int.inductionOn'_sub_one h]
  simp

variable (hm : ∀ x y, d (x ⊓ y) + d (x ⊔ y) = d x + d y)
  (hd : Monotone d)
include hm

lemma gain_next (i : ℤ) (x) : p.gain (i+1) x = d x - d (p.down i x) := by
  have h := hm (p.l (i+1) x) (p.r (i+1) x)
  have he : d (p.down i x) = d (p.l (i+1) x ⊓ p.r (i+1) x) := by
    rw [← p.deg_r i (p.down i x), ← p.deg_l (i+1) (p.r i _),
      down, OrderIso.map_inf, OrderIso.map_inf, p.commute,
      OrderIso.apply_symm_apply, OrderIso.apply_symm_apply, inf_comm]
  rw [← he, p.deg_l, p.deg_r] at h
  unfold gain up
  linarith only [h]

include hd

lemma gain_up (i : ℤ) (x) :
    p.gain (i+1) (p.up i x) ≤ p.gain i x := by
  rw [p.gain_next hm]
  exact sub_le_sub_left (hd ((p.up_le i).mp le_rfl)) _

lemma gain_down (i : ℤ) (x) :
    p.gain i (p.down i x) ≤ p.gain (i+1) x := by
  rw [p.gain_next hm]
  exact sub_le_sub (hd ((p.up_le i).mpr le_rfl)) le_rfl

lemma gain_walk (x i) : p.gain i (p.walk x i) ≤ p.gain 0 x := by
  induction i using Int.inductionOn' (b := 0) with
  | zero => rw [p.walk_zero]
  | succ i hi ih =>
    rw [p.walk_pos hi]
    exact (p.gain_up hm hd ..).trans ih
  | pred i hi ih =>
    rw [p.walk_neg (by omega : i - 1 < 0)]
    apply (p.gain_down hm hd ..).trans
    simpa using ih

lemma tight_walk (x) : p.Tight (p.gain 0 x) (p.walk x) where
  path i := by
    rcases lt_or_ge i 0 with hi|hi
    · exact (p.up_le _).mpr (p.walk_neg hi x).le
    · exact (p.walk_pos hi x).ge
  bound i := by
    rcases lt_or_ge i 0 with hi|hi
    · rw [p.walk_neg hi, ← p.gain_next hm]
      exact p.gain_walk hm hd ..
    · rw [p.walk_pos hi]
      exact p.gain_walk hm hd ..

omit hm hd

variable {p} {x y : ℤ → L}

lemma Path.left (h : p.Path x) (i) : p.l i (x i) ≤ x (i+1) :=
  le_sup_left.trans (h i)

lemma Path.right (h : p.Path x) (i) : p.r i (x i) ≤ x (i+1) :=
  le_sup_right.trans (h i)

lemma Path.sup (hx : p.Path x) (hy : p.Path y) : p.Path (fun i => x i ⊔ y i) := by
  intro i
  simp only [up, OrderIso.map_sup]
  exact sup_le (sup_le_sup (hx.left i) (hy.left i)) (sup_le_sup (hx.right i) (hy.right i))

lemma Path.inf (hx : p.Path x) (hy : p.Path y) : p.Path (fun i => x i ⊓ y i) := by
  intro i
  simp only [up, OrderIso.map_inf]
  exact sup_le (inf_le_inf (hx.left i) (hy.left i)) (inf_le_inf (hx.right i) (hy.right i))

variable {a b m : ℝ}

lemma Tight.mono (h : p.Tight a x) (ha : a ≤ b) : p.Tight b x :=
  ⟨h.path, fun i => (h.bound i).trans ha⟩

include hd

lemma Path.step (h : p.Path x) (hl : ∀ i z, m ≤ p.gain i z) (i) :
    m ≤ d (x (i+1)) - d (x i) :=
  (hl i (x i)).trans (sub_le_sub (hd (h i)) le_rfl)

include hm

lemma Tight.sup (hx : p.Tight a x) (hy : p.Tight b y)
    (hl : ∀ i z, m ≤ p.gain i z) :
    p.Tight (a+b-m) (fun i => x i ⊔ y i) where
  path := hx.path.sup hy.path
  bound i := by
    linarith only [hx.bound i, hy.bound i, (hx.path.inf hy.path).step hd hl i,
      hm (x i) (y i), hm (x (i+1)) (y (i+1))]

omit hm

/-- Linear degree control at every index, including backwards. -/
lemma Tight.degree (h : p.Tight a x) (hl : ∀ i z, m ≤ p.gain i z) (i : ℤ) :
    |d (x i) - (d (x 0) + i * m)| ≤ |(i:ℝ)| * (a-m) := by
  have hm : m ≤ a := (h.path.step hd hl 0).trans (h.bound 0)
  induction i using Int.inductionOn' (b := 0) with
  | zero => simp
  | succ i hi ih =>
    have hi' : 0 ≤ (i : ℝ) := by exact_mod_cast hi
    rw [abs_of_nonneg hi', abs_le] at ih
    rw [Int.cast_add, Int.cast_one, abs_of_nonneg (add_nonneg hi' zero_le_one), abs_le]
    constructor <;> linarith only [hm, ih, h.bound i, h.path.step hd hl i]
  | pred i hi ih =>
    have hi' : (i : ℝ) ≤ 0 := by exact_mod_cast hi
    rw [abs_of_nonpos hi', abs_le] at ih
    rw [Int.cast_sub, Int.cast_one, abs_of_nonpos (sub_nonpos.mpr (hi'.trans zero_le_one)), abs_le]
    have hl := h.path.step hd hl (i-1)
    have hu := h.bound (i-1)
    rw [sub_add_cancel] at hl hu
    constructor <;> linarith only [hm, ih, hl, hu]
