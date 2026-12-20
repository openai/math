module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Module

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Velo

/-- Admissible segment parameter. -/
abbrev UnitSeg (t : ℝ) : Prop := 0 ≤ t ∧ t ≤ 1

lemma UnitSeg.compl {t} (h : UnitSeg t) : UnitSeg (1-t) :=
  ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩
lemma half : UnitSeg (1/2) := by constructor <;> norm_num

/-- Fold along the equator: sup at positive parameter, inf at negative. -/
def fold {P} [Lattice P] (s : ℝ) (x y : P) : P :=
  if s < 0 then x ⊓ y else x ⊔ y
@[simp] lemma fold_self {P} [Lattice P] (s : ℝ) (x : P) :
    fold s x x = x := by simp [fold]

/-- Squared CAT geometry with a lattice and unit. -/
class Kit (P : Type*) [Lattice P] [Zero P] where
  /-- Squared distance. -/
  D : P → P → ℝ
  /-- Segment, used at parameters in [0,1]. -/
  seg : P → P → ℝ → P
  /-- Translate by unit times a real. -/
  shift : P → ℝ → P
  /-- Trace vs origin. -/
  tr : P → ℝ
  D_nn (x y : P) : 0 ≤ D x y
  D_zero {x y : P} : D x y = 0 ↔ x = y
  D_sym (x y : P) : D x y = D y x
  cat (x y z : P) {t} : UnitSeg t →
    D (seg x y t) z ≤ (1-t) * D x z + t * D y z - t*(1-t) * D x y
  D_seg (x y : P) {s t} : UnitSeg s → UnitSeg t →
    D (seg x y s) (seg x y t) = (s-t)^2 * D x y
  seg_mono {x y u v : P} {t} : UnitSeg t → x ≤ u → y ≤ v → seg x y t ≤ seg u v t
  sorting (x y u v : P) : D (x ⊓ y) (u ⊓ v) + D (x ⊔ y) (u ⊔ v) ≤ D x u + D y v
  D_top (x y : P) : D x (x ⊔ y) + D (x ⊔ y) y = D x y
  D_bot (x y : P) : D x (x ⊓ y) + D (x ⊓ y) y = D x y
  D_sort (x y : P) : D (x ⊓ y) (x ⊔ y) = D x y
  fold_seg (x y : P) {t} : UnitSeg t →
    fold (t-1/2) (seg x y t) (seg x y (1-t)) = seg (x ⊓ y) (x ⊔ y) t
  D_shift (x y : P) (c : ℝ) :
    D (shift x c) y = D x y + 2*c*(tr x - tr y) + c^2
  tr_shift (x : P) (c : ℝ) : tr (shift x c) = tr x + c
  tr_zero : tr (0:P) = 0
  tr_strict {x y : P} : x < y → tr x < tr y
  /-- Quadratic remainder for positive-part square. -/
  D_taylor (x y : P) (c : ℝ) :
    |D (shift x c ⊔ y) y - D (x ⊔ y) y - 2*c*(tr (x ⊔ y) - tr y)| ≤ c^2
  /-- No escape of second moment. -/
  D_tail (x y : P) (ε : ℝ) (h : 0 < ε) :
    ∃ T : ℝ, ∀ t ≥ T, D (shift x (-t) ⊔ y) y ≤ ε

export Kit (D seg shift tr D_nn D_zero D_sym cat D_seg seg_mono sorting D_top D_bot
  D_sort fold_seg D_shift tr_shift tr_zero tr_strict D_taylor D_tail)
attribute [simp] Kit.tr_zero

variable {P : Type*} [Lattice P] [Zero P] [Kit P]

@[simp] lemma D_self (x : P) : D x x = 0 := D_zero.mpr rfl

lemma eq_of_D {x y : P} (h : D x y ≤ 0) : x = y := D_zero.mp (le_antisymm h (D_nn ..))

lemma D_triangle (x y z : P) : D x z ≤ 2 * (D x y + D y z) := by
  rw [D_sym y z]
  linear_combination 4 * (cat x z y half) + 4 * (D_nn (seg x z (1/2)) y)

lemma D_quad (x y z w : P) :
    D x y + D z w ≤ D x z + D x w + D y z + D y w := by
  let m := seg x y (1/2)
  have h := D_triangle z m w
  rw [D_sym z m] at h
  unfold m at h
  linear_combination h + 2 * cat x y z half + 2 * cat x y w half

lemma D_mid (x y z w : P) :
    2 * D (seg x y (1/2)) (seg z w (1/2)) ≤ D x z + D y w := by
  have h := cat x y (seg z w (1/2)) half
  rw [D_sym x (seg ..), D_sym y (seg ..)] at h
  have hx := cat z w x half
  rw [D_sym z x, D_sym w x] at hx
  have hy := cat z w y half
  rw [D_sym z y, D_sym w y] at hy
  have q := D_quad x w y z
  rw [D_sym w y, D_sym w z] at q
  linear_combination 2*h + hx + hy + q/2

lemma D_fold (x y z w : P) (t : ℝ) :
    D (fold t x y) (fold t z w) ≤ D x z + D y w := by
  refine le_trans ?_ (sorting x y z w)
  unfold fold
  split
  · exact le_add_of_nonneg_right (D_nn ..)
  · exact le_add_of_nonneg_left (D_nn ..)

lemma D_shift₂ (x y : P) (a b : ℝ) :
    D (shift x a) (shift y b) =
      D x y + 2*(a-b)*(tr x - tr y) + (a-b)^2 := by
  rw [D_shift, D_sym x, D_shift, D_sym y x, tr_shift]
  ring

@[simp] lemma shift_zero (x : P) : shift x 0 = x := by
  apply eq_of_D
  simp [D_shift]

lemma shift_add (x : P) (a b : ℝ) : shift (shift x a) b = shift x (a+b) := by
  apply eq_of_D
  rw [D_shift₂, D_shift, D_self, tr_shift]
  exact le_of_eq (by ring)

lemma tr_sq_le (x y : P) : (tr x - tr y)^2 ≤ D x y := by
  have h := D_nn (shift x (tr y - tr x)) y
  rw [D_shift] at h
  linear_combination h

lemma tr_mono {x y : P} (h : x ≤ y) : tr x ≤ tr y :=
  (StrictMono.monotone fun _ _ => tr_strict) h

/-- Polarization with respect to basepoint 0. -/
def pair (x y : P) : ℝ := (D x 0 + D y 0 - D x y) / 2

lemma pair_sym (x y : P) : pair x y = pair y x := by unfold pair; rw [D_sym x y, add_comm]

@[simp] lemma pair_self (x : P) : pair x x = D x 0 := by
  unfold pair
  rw [D_self]
  ring

@[simp] lemma pair_zero (x : P) : pair x 0 = 0 := by simp [pair]

@[simp] lemma zero_pair (x : P) : pair 0 x = 0 := by rw [pair_sym, pair_zero]

lemma pair_shift (x y : P) (a : ℝ) :
    pair (shift x a) y = pair x y + a*tr y := by
  unfold pair
  rw [D_shift, D_shift, tr_zero]
  ring

lemma pair_diff_mono {x y u v : P} (h : x ≤ y) (g : u ≤ v) :
    pair y u - pair x u ≤ pair y v - pair x v := by
  have k := sorting x y v u
  rw [inf_eq_left.mpr h, sup_eq_right.mpr h, inf_eq_right.mpr g, sup_eq_left.mpr g] at k
  unfold pair
  linear_combination k/2

lemma pair_mono {x y u : P} (h : x ≤ y) (g : 0 ≤ u) :
    pair x u ≤ pair y u := by
  simpa using pair_diff_mono h g
lemma pair_pos {x : P} (hx : 0 < x) : 0 < pair x x := by
  rw [pair_self]
  exact (D_nn ..).lt_of_ne (Ne.symm (mt D_zero.mp hx.ne'))

lemma pair_disjoint {x y : P} (h : x ⊓ y = 0) : pair x y = 0 := by
  have g := D_bot x y
  rw [h, D_sym 0 y] at g
  unfold pair
  rw [g]
  ring

lemma pair_orth_sup (x y : P) :
    pair (x ⊔ y) (x ⊔ y) + pair x y = pair (x ⊔ y) y + pair x (x ⊔ y) := by
  unfold pair
  rw [D_self]
  linear_combination (D_top x y)/2

/-- Entire geodesic with speed squared k (no strict positivity required). -/
def Runs (f : ℝ → P) (k : ℝ) : Prop :=
  ∀ s t, D (f s) (f t) = (s-t)^2 * k

theorem runs_shift (x : P) : Runs (shift x) 1 := by
  intro s t
  rw [D_shift₂, D_self]
  ring

lemma Runs.seg_eq {f : ℝ → P} {k} (h : Runs f k) (x y : ℝ) {t : ℝ} (ht : UnitSeg t) :
    seg (f x) (f y) t = f ((1-t)*x+t*y) := by
  apply eq_of_D
  refine le_trans (cat _ _ _ ht) (le_of_eq ?_)
  rw [h, h, h]
  ring

lemma Runs.reparam {f : ℝ → P} {k} (h : Runs f k) (a b : ℝ) :
    Runs (fun t => f (a+t*b)) (b^2*k) := by
  intro x y
  rw [h]
  ring

/-- Parallel lines: bounded distance implies constant distance. -/
lemma Runs.parallel {f g : ℝ → P} {k k'} (hf : Runs f k) (hg : Runs g k') {M : ℝ}
    (h : ∀ t, D (f t) (g t) ≤ M) (a b : ℝ) :
    D (f a) (g a) = D (f b) (g b) := by
  let d (x : ℝ) := D (f x) (g x)
  let R := ⨆ x, d x
  have hb : BddAbove (Set.range d) := ⟨M, Set.forall_mem_range.mpr h⟩
  have e (x) : d x = R := by
    have q : R ≤ (d x + R)/2 := by
      refine ciSup_le fun t => ?_
      let y := 2*t-x
      have m := D_mid (f x) (f y) (g x) (g y)
      rw [hf.seg_eq _ _ half, hg.seg_eq _ _ half, show (1-1/2)*x+1/2*y=t by unfold y; ring] at m
      change 2 * d t ≤ d x + d y at m
      linear_combination (m + le_ciSup hb y)/2
    exact le_antisymm (le_ciSup hb x) (by linarith only [q])
  exact (e a).trans (e b).symm

lemma Runs.parallel_shift {f g : ℝ → P} {k k'} (hf : Runs f k) (hg : Runs g k') {M : ℝ}
    (h : ∀ t, D (f t) (g t) ≤ M) (a b t : ℝ) :
    D (f (a+t)) (g (b+t)) = D (f a) (g b) := by
  have v := (hf.reparam a 1).parallel (hg.reparam b 1)
    (M := 2 * (M + (a-b)^2*k'))
  simp only [mul_one] at v
  simpa only [add_zero] using v (fun r => by
    refine le_trans (D_triangle _ (g (a+r)) _) ?_
    rw [hg (a+r) (b+r), show a+r-(b+r)=a-b by ring]
    exact mul_le_mul_of_nonneg_left (add_le_add (h _) le_rfl) (by norm_num)) t 0

/-- Take an absolute value of the velocity. -/
lemma Runs.folded {f : ℝ → P} {k} (hf : Runs f k) :
    Runs (fun t => fold t (f t) (f (-t))) k := by
  intro a b
  obtain ⟨r, hr, ha, hb⟩ : ∃ r : ℝ, 0 < r ∧ |a| ≤ r ∧ |b| ≤ r :=
    ⟨|a|+|b|+1, by positivity, by linarith only [abs_nonneg b], by linarith only [abs_nonneg a]⟩
  let t x := (x+r)/(2*r)
  have pos : 0 < 2*r := by positivity
  have ht {x} (h : |x| ≤ r) : UnitSeg (t x) := by
    rcases abs_le.mp h with ⟨h₁,h₂⟩
    exact ⟨div_nonneg (by linarith only [h₁]) pos.le,
      (div_le_iff₀ pos).mpr (by linarith only [h₂])⟩
  have e {x} (h : |x| ≤ r) :
      fold x (f x) (f (-x)) =
      seg (f (-r) ⊓ f r) (f (-r) ⊔ f r) (t x) := by
    have p : t x - 1/2 < 0 ↔ x < 0 := by
      rw [sub_neg]
      unfold t
      rw [div_lt_iff₀ pos]
      constructor <;> intro g <;> linarith only [g]
    rw [← fold_seg _ _ (ht h), hf.seg_eq _ _ (ht h), hf.seg_eq _ _ (ht h).compl,
      show (1-t x)* -r+t x*r=x by unfold t; field_simp; ring,
      show (1-(1-t x))* -r+(1-t x)*r= -x by unfold t; field_simp; ring]
    simp only [fold, p]
  dsimp only
  rw [e ha, e hb, D_seg _ _ (ht ha) (ht hb), D_sort, hf]
  unfold t
  field_simp
  ring

end OAI.NumberTheory.RankCircuits.Velo
