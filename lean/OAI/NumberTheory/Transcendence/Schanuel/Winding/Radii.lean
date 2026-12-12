module

public import OAI.NumberTheory.Transcendence.Schanuel.Winding.Parameters
public import OAI.NumberTheory.Transcendence.Schanuel.Window.Flag

/-!
# Two radii

Metric part of the center recovery estimate (Schanuel §K.4).
Assume two sets of window innovations (flag allocated to two inputs),
with small mean volume excess and (after an adjustment) small deficit
in volume of meet across the two sets. The second input is near a
reference. Show that the first innovations are close on average to
the same reference among windows, and even read off the middle window
of *any* close input having monotone innovations.

Also record error propagation for candidate terms.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Winding

open ShiftedLattice Window

section

variable {X Y : Type*} [Lattice X] [Book X] [Lattice Y] [Book Y]
variable [MetricSpace Y]
variable {P : ℕ}

/-- Estimates at one radius.

`I`: window innovations flag.
`s`: reference at window level.
`x`: Fourier batch.
`z`: adjusted innovations.
-/
structure Spoke (I : Fin P → X → Y) (L ε : ℝ) (s : Y) (x : X) (z : Fin P → Y) :
    Prop where
  budget : vol x ≤ vol s + ε^2/L
  strip : ∀ p, Strip (z p) s (5*L)
  tax : ∀ p, vol (z p) ≤ vol (I p x) + ε^2/L
  change : ∀ p, |dist (z p) s - dist (I p x) s| ≤ ε

namespace Spoke

variable {I : Fin P → X → Y} {L ε : ℝ} {s : Y} {x x' : X} {z z' : Fin P → Y}

lemma excess (h : Spoke I L ε s x z) (hi : Flag I) :
    ∑ p, (vol (z p) - vol s) ≤ P * (2*(ε^2/L)) := by
  have t := Finset.sum_le_sum (s := Finset.univ) (fun p _ => h.tax p)
  rw [Finset.sum_add_distrib, hi.vol_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at t
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have b := mul_le_mul_of_nonneg_left h.budget (Nat.cast_nonneg (α := ℝ) P)
  linear_combination t + b

lemma loss (h : Spoke I L ε s x z) (k : Spoke I L ε s x' z') (p : Fin P) :
    vol s - vol (z p ⊓ z' p) ≤ 5*L := by
  have d := vol_mono (le_inf (h.strip p).lower (k.strip p).lower)
  rw [vol_shift] at d
  linear_combination d

variable [Priced Y]
variable {ι : Type} {w : Presentation.ThermalScale ι} {m : ι → ℕ} {u v : ℝ}

lemma apart (h : Spoke I L ε s x z) (k : Spoke I L ε s x' z')
    (hi : Flag I) (wok : WidthOK w P m u v L ε)
    (pair : ∀ p, Good L ε p → vol s ≤ vol (z p ⊓ z' p)) :
    ∑ p, dist (z p) (z' p)^2 ≤ P * (60*ε^2) := by
  have e := wok.L_pos
  have loss := wok.deficit_sum _ (fun p => (h.loss k p).trans (by gcongr; norm_num))
    (fun p gp => sub_nonpos.mpr (pair p gp))
  have per p :
      dist (z p) (z' p)^2 ≤
        (10*L) * ((vol (z p) - vol s) + (vol (z' p) - vol s) +
          2*(vol s - vol (z p ⊓ z' p))) := by
    have t := ((h.strip p).trans (k.strip p).symm).dist_sq_le
    rw [gap_eq_inf, gap_eq_inf, inf_comm (z' p)] at t
    linear_combination t
  apply (Finset.sum_le_sum (fun p _ => per p)).trans
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (h.excess hi) (k.excess hi))
      (mul_le_mul_of_nonneg_left loss (by norm_num))) (by positivity)).trans
  exact le_of_eq (by field_simp; ring)

/-- Use an adjustment that preserves calls and moves the window
reference by only ε²/L in Strip. -/
lemma of_calls (hi : Flag I) (wok : WidthOK w P m u v L ε)
    (budget : vol x ≤ vol s + ε^2/L)
    {a : X} (ha : ∀ p, I p a = s)
    (near : Strip x a (4*L))
    {t : Y} (moved : Strip t s (ε^2/L))
    (calls : ∀ p, call (z p) t = call (I p x) s ∧ call t (z p) = call s (I p x)) :
    Spoke I L ε s x z where
  budget := budget
  strip p := by
    have j : Strip (z p) t (4*L) := by
      rw [strip_iff, (calls p).1, (calls p).2, ← strip_iff, ← ha p]
      exact hi.strip near p
    exact (j.trans (moved.mono (wok.fee_le.trans (wok.small.trans wok.one_L)))).mono
      (by linarith)
  tax p := by
    have ht := vol_mono moved.1
    rw [vol_shift] at ht
    have g := congrFun (calls p).1 0
    have d := congrFun (calls p).2 0
    simp only [call, shift_zero, gap] at g d
    rw [sup_comm t, sup_comm s] at g
    linear_combination ht + d - g
  change p := by
    have e : dist (z p) t = dist (I p x) s := by
      rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, Priced.dist_sq, Priced.dist_sq,
        (calls p).1, (calls p).2]
    rw [← e, dist_comm (z p), dist_comm (z p)]
    exact (abs_dist_sub_le _ _ _).trans (moved.symm.dist_le.trans wok.fee_le)

private lemma sq_four {a b c d t : ℝ} (ht : 0 ≤ t) (g : t ≤ a + b + c + d) :
    t^2 ≤ 4 * (a^2 + b^2 + c^2 + d^2) := by
  apply (pow_le_pow_left₀ ht g 2).trans
  linear_combination sq_nonneg (a+b-c-d) + 2*sq_nonneg (a-b) + 2*sq_nonneg (c-d)

variable [MetricSpace X] [Priced X]

/-- Read the middle innovation of an input `b` close to the first batch. -/
lemma recover (h : Spoke I L ε s x z) (k : Spoke I L ε s x' z')
    (hi : Flag I) (wok : WidthOK w P m u v L ε)
    (pair : ∀ p, Good L ε p → vol s ≤ vol (z p ⊓ z' p))
    {a b : X} (ha : ∀ p, I p a = s) (ea : dist x' a ≤ 4*ε)
    (hb : Monotone (fun p => I p b)) (eb : dist x b ≤ 20*ε)
    {p : Fin P} (hp : p.val = P/2) :
    dist (I p b) s ≤ 64*ε := by
  have pp : 0 < (P:ℝ) := by exact_mod_cast p.pos
  have bound q :
      dist (I q b) s ≤ dist (I q x) (I q b) + dist (z q) (z' q)
        + dist (I q x') (I q a) + 2*ε := by
    rw [ha, dist_comm (I q x)]
    linear_combination
      dist_triangle (I q b) (I q x) s + (abs_le.mp (h.change q)).1 +
      dist_triangle (z q) (z' q) s + (abs_le.mp (k.change q)).2
  have total : ∑ q, dist (I q b) s ^ 2 ≤ P * (1920 * ε^2) := by
    have A := (hi.dist_sum_le x' a).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg ea 2) pp.le)
    have B := (hi.dist_sum_le x b).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg eb 2) pp.le)
    apply (Finset.sum_le_sum (fun q _ => sq_four dist_nonneg (bound q))).trans
    rw [← Finset.mul_sum]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    linear_combination 4*A + 4*B + 4*h.apart k hi wok pair
  have := wok.pos
  refine (sq_le_sq₀ dist_nonneg (by positivity : 0 ≤ 64*ε)).mp
    ((half_le_twice_avg (.inl hb) s p hp).trans ?_)
  have Q := (div_le_iff₀' pp).mpr total
  linear_combination 2*Q + 256*sq_nonneg ε

end Spoke
end

open Pairing

/-- Propagate small squared errors through candidate terms. -/
lemma reading_error {X : Type*} [Lattice X] [Book X] [MetricSpace X] [Priced X]
    {α : Type*} (T : Term α) {x y : α → X} {e : ℝ}
    (h : ∀ a ∈ T.support, dist (x a) (y a)^2 ≤ e) :
    dist (T.read x) (T.read y)^2 ≤ T.size * e := by
  induction T with
  | leaf a t => simpa [Term.read] using h a (by simp)
  | sup _ _ l r =>
    rw [Term.size, Nat.cast_add, add_mul]
    refine le_trans ?_ (add_le_add (l fun _ i => h _ (by simp [i]))
      (r fun _ i => h _ (by simp [i])))
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans (dist_sup_inf_le ..)
  | inf _ _ l r =>
    rw [Term.size, Nat.cast_add, add_mul]
    refine le_trans ?_ (add_le_add (l fun _ i => h _ (by simp [i]))
      (r fun _ i => h _ (by simp [i])))
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans (dist_sup_inf_le ..)

end OAI.NumberTheory.Transcendence.Schanuel.Winding
