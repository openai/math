module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Tracks

/-!
# Frames and crossings on tracks

Supplement to `Tracks` for height. The height packet uses one layout per
choice of a coarse probe. Permit varying layout index types; in particular
use the corresponding dependent version `FramesRule` of `FrameRule`.

Estimate fees too for the cross between a frame and a track on the other
side, at different depth.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT

open ArithmeticGeometry.Langlands

open Word Real

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {G : Type} [Group G] [TopologicalSpace G]
variable {C D : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]
  [Abel D] [Measured D] [LengthComplete D]
variable {k a b d n : ℕ} (c : Codec E K) (R : Rows G K)
open Panel


def Placements (k : ℕ) (d : G → R.ι → K) {ι : R.ι → Type} (g : ∀ i, ι i → G) :=
  ∃ h : R.ι → G, ApproxBasis (d ∘ h) k ∧ ∀ i j, R.Congr (k+1) (g i j) (h i)

def FramesRule (k : ℕ) (F : ℝ) : Prop :=
  ∀ {C D : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]
    [Abel D] [Measured D] [LengthComplete D] {b n : ℕ} (hb : b ≤ n)
    (P : Panel (Tape R n) C D) {X : C} {A η : ℝ}, Cap R P A → 0 < η →
  ∀ {ι : R.ι → Type} [∀ i, Finite (ι i)] (L : ∀ i, Layout X (ι i)), (∀ i, (L i).Fine (η^2)) →
  ∀ (g : ∀ i, ι i → G) z, let err := F * (√P.rate + η * A) * dist z 0
    (Placements R k R.col g →
      (∑ i, pairing (low c R P hb (L i) (g i)) z) +
        pairing (stop c R P X hb) z ≤ err) ∧
    (Placements R k R.row g →
      ((∑ i, pairing (high c R P hb (L i) (g i)) z) + pairing (back R P X) z) +
        pairing (stop c R P X hb) z ≤ err)


variable {R c} in
theorem FramesRule.single {F : ℝ} (h : FramesRule c R k F) : FrameRule c R k F :=
  fun hb P _ _ _ cap pos _ _ L fine g => h hb P cap pos L fine g

namespace Shop

structure Row (G : Type) {C : Ac.{0}} [Abel C] [Measured C] (X : C) (η : ℝ) where
  ι : Type
  [finite : Fintype ι]
  lay : Layout X ι
  g : ι → G
  square : lay.Fine (η^2)
  fine : lay.Fine η

attribute [instance] Row.finite

variable {X : C} {η : ℝ}

/-- Coupling of any two opposite rows. -/
structure Span (u v : Row G X η) where
  lay : Layout X (u.ι × v.ι)
  fine : lay.Fine η
  fst : lay.Refines (len C) u.lay Prod.fst (η^4)
  snd : lay.Refines (len C) v.lay Prod.snd (η^4)

def Span.spot {u v : Row G X η} (_ : Span u v) (n : ℕ) (i : u.ι × v.ι) :=
  red n (R.coeff (v.g i.2 * (u.g i.1)⁻¹))

def Paid {u v : Row G X η} (S : Span u v) (n a d : ℕ) (L z : ℝ) : Prop :=
  ∃ bad : Set (u.ι × v.ι), rk (S.lay.split.part bad) ≤ z ∧
    ∀ i ∉ bad, 0 < rk (S.lay.split.block i) →
      CheapWord c (S.spot R n i) L (L + (d-a:ℝ) * log c.base)

structure Shelf (P : Panel (Tape R n) C D) (X : C)
    (k b : ℕ) (A η L z : ℝ) : Prop where
  sparse : P.Sparse
  size : len C X = 1
  unit : P.rate * (b * bps K) ≤ 1
  cap : Cap R P A
  bn : b ≤ n
  L0 : 0 ≤ L
  eta : 0 < η
  small : η ^ 4 ≤ z
  toll : 2001 * evalConst * η * A * A ≤ z
  frame : ∃ F, FramesRule c R k F ∧ F * (√P.rate + η * A) ≤ z
  lanes : ∃ T, 0 ≤ T ∧ Tile.Cross.{0} T ∧ ∀ a ≤ b, P.rate * laneFee c R T a n ≤ z
  cheap : P.rate * goodFee c L ≤ z
  carry : P.rate * log c.carry ≤ z

section
omit [LengthComplete C]
variable (P : Panel (Tape R n) C D)
abbrev Row.low (u : Row G X η) (ha : a ≤ n) :=
  LT.low c R P ha u.lay u.g
abbrev Row.high (u : Row G X η) (ha : a ≤ n) :=
  LT.high c R P ha u.lay u.g
end

namespace Shelf

variable {R c} {P : Panel (Tape R n) C D} {L A z : ℝ}
  (s : Shelf c R P X k b A η L z)
include s

section
omit [LengthComplete C]

theorem nonneg : 0 ≤ z := (by positivity : 0 ≤ η ^ 4).trans s.small

theorem width {a} (ha : a ≤ b) : P.rate * (a * bps K) ≤ 1 :=
  le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ha) bps_pos.le) P.rate_nonneg) s.unit

variable [BookAPI]

theorem block (hab : a ≤ b) (ha : a ≤ n) (hd : d ≤ n) (g h : G) (Y : C) :
    |pairing (P.book Y (erase c R ha g).negPoint)
      (P.book Y (glance c R hd h).point) +
        len C Y * (P.rate * (Tile.word c ha).gain (Tile.word c hd)
          (red n (R.coeff (h * g⁻¹))))| ≤ len C Y * z := by
  obtain ⟨T, hT, cross, fee⟩ := s.lanes
  have e := lane c R hT cross ha hd g h (P.book Y) (s.sparse Y)
  rw [book_rate, mul_assoc, mul_assoc] at e
  exact e.trans (mul_le_mul_of_nonneg_left (fee a hab) ((len C).nonneg Y))

end

variable [EvalAPI] [BookAPI]

theorem crossed (hab : a ≤ b) (ha : a ≤ n) (hd : d ≤ n)
    {u v : Row G X η} {S : Span u v} (hc : Paid c R S n a d L z) :
    -(36*z) ≤ pairing (u.low c R P ha) (v.high c R P hd) := by
  classical
  obtain ⟨bad, cost, cheap⟩ := hc
  have v17 : len C S.lay.obj ≤ 17 := by linarith [s.size, (abs_le.mp
    ((S.lay.pack.variation_le_defect _).trans S.fine.defect_le_one)).2]
  have budget : -(36*z) + z ≤ -(len C S.lay.obj * (2*z) + rk (S.lay.split.part bad)) := by
    have := s.nonneg
    linear_combination 2*z*v17 + cost
  have t := abs_sub_le_iff.mp ((P.eval_pair_common S.fine u.fine v.fine S.fst S.snd
    (s.cap.calm_low c ha u.g) (s.cap.calm_high c hd v.g)).trans s.toll)
  refine (le_of_add_le_add_right (budget.trans (le_trans ?_ (sub_le_iff_le_add'.mp t.2))))
  rw [S.lay.split.len_eq, show bad = ↑(Finset.univ.filter fun i => i ∈ bad) by ext; simp,
    Sb.rk_eq, S.lay.split.len_part_finset, Finset.sum_mul, Finset.sum_filter,
    ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  let Y := (S.lay.split.block i).obj
  let gain := (Tile.word c ha).gain (Tile.word c hd) (S.spot R n i)
  have m : len C Y * (P.rate * gain) ≤ len C Y*z + (if i ∈ bad then len C Y else 0) := by
    split
    · rw [← mul_add_one]
      apply mul_le_mul_of_nonneg_left _ ((len C).nonneg _)
      refine (mul_le_mul_of_nonneg_left (default_gain ..) P.rate_nonneg).trans ?_
      rw [defaultFee, mul_add, add_comm]; exact add_le_add s.carry (s.width hab)
    · rename_i hi
      rcases ((len C).nonneg Y).eq_or_lt with h | h
      · simp [← h]
      rw [add_zero]
      exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
        (cheap_gain c ha hd s.L0 (cheap i hi h)) P.rate_nonneg).trans s.cheap) h.le
  change -(len C Y * (2*z) + (if i ∈ bad then len C Y else 0)) ≤ _
  have p := (abs_le.mp (s.block hab ha hd (u.g i.1) (v.g i.2) Y)).1
  unfold gain Span.spot at m
  linear_combination p + m

omit [BookAPI] in
theorem pair_book (u : Row G X η) {x : u.ι → BookPoint (Tape R n)}
    (hx : P.Calm x A) {w} (hw : P.amp w ≤ A)
    (t : ℝ) (ht : |t| ≤ 1)
    (h : ∀ i Y, pairing (P.book Y (x i)) (P.book Y w) = len C Y*t) :
    t - 2*z ≤ pairing (P.eval u.lay x) (P.book X w) := by
  have m := P.eval_pair_move u.fine hx (P.calm_const hw) (P.evalSpec.thin u.fine hx).1
    (by rw [dist_self]; exact mul_nonneg (mul_nonneg evalConst_pos.le s.eta.le) hx.1)
    (P.eval_dist_book u.fine hw)
  simp only [h] at m
  change |_ - ∑ i, (len C).sb (u.lay.split.block i)*t| ≤ _ at m
  rw [← Finset.sum_mul, ← u.lay.split.len_eq] at m
  have g : |len C u.lay.obj * t - t| ≤ z := by
    rw [← sub_one_mul, abs_mul, ← s.size]
    exact (mul_le_of_le_one_right (abs_nonneg _) ht).trans
      (((u.lay.pack.variation_le_defect _).trans u.fine.defect).trans s.small)
  linear_combination (abs_le.mp (m.trans s.toll)).1 + (abs_le.mp g).1

theorem pair_back (hab : a ≤ b) (ha : a ≤ n) (u : Row G X η) :
    P.rate * (a * bps K) - 2*z ≤ pairing (u.low c R P ha) (back R P X) :=
  s.pair_book u (s.cap.calm_low c ha u.g) s.cap.back _
    (by rw [abs_of_nonneg (mul_nonneg P.rate_nonneg
         (mul_nonneg (by positivity) bps_pos.le))]; exact s.width hab)
    fun i Y => by rw [erase_pair_back, book_rate, mul_assoc]

theorem pair_stop (hab : a ≤ b) (ha : a ≤ n) (u : Row G X η) :
    -(P.rate * (a * bps K)) - 2*z ≤ pairing (u.low c R P ha) (stop c R P X s.bn) :=
  s.pair_book u (s.cap.calm_low c ha u.g) (s.cap.reading _) _
    (by rw [abs_neg, abs_of_nonneg (mul_nonneg P.rate_nonneg
         (mul_nonneg (by positivity) bps_pos.le))]; exact s.width hab)
    fun i Y => by rw [erase_pair_front c R _ ha s.bn hab, book_rate, mul_assoc, mul_neg]

omit [BookAPI] in
theorem pair_stop_high (hbd : b ≤ d) (hd : d ≤ n) (v : Row G X η) :
    0 - 2*z ≤ pairing (v.high c R P hd) (stop c R P X s.bn) :=
  s.pair_book v (s.cap.calm_high c hd v.g) (s.cap.reading _) _ (by norm_num)
    fun i Y => by rw [(P.book Y).pairing_indep (glance_indep c R s.bn hd hbd _), mul_zero]

end Shelf
end Shop
end OAI.NumberTheory.Langlands.WeightMonodromy.LT
