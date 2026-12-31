module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shelf
public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Corner

/-!
# A square of tracks

A dependent arrangement here: the layout indices can vary freely among
all frame and main rows.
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
open Corner

namespace Shop

variable {X : C} {η : ℝ}

def leak (z : ℝ) := 40*(Fintype.card R.ι + 1:ℝ)^2*z

structure Window (R : Rows G K) {C : Ac.{0}} [Abel C] [Measured C] (X : C) (η : ℝ) where
  low : Row G X η
  high : Row G X η
  lf : R.ι → Row G X η
  hf : R.ι → Row G X η
  edge : Span low high
  lh (j) : Span low (hf j)
  hl (i) : Span (lf i) high
  both (i j) : Span (lf i) (hf j)

variable {R} (W : Window R X η)

structure Good (k n a b d : ℕ) (L z : ℝ) : Prop where
  ab : a ≤ b
  bd : b ≤ d
  dn : d ≤ n
  lf : Placements R k R.col (fun i => (W.lf i).g)
  hf : Placements R k R.row (fun i => (W.hf i).g)
  low j : Paid c R (W.lh j) n a b L z
  high i : Paid c R (W.hl i) n b d L z
  both i j : Paid c R (W.both i j) n b b L z

section
variable (P : Panel (Tape R n) C D)

def dl (hb : b ≤ n) (i) := (W.lf i).low c R P hb

def dh (hb : b ≤ n) : Option R.ι → Flag (P.J X)
  | .none => back R P X
  | .some i => (W.hf i).high c R P hb

end

namespace Shelf

variable {c} {P : Panel (Tape R n) C D} {A L z : ℝ} (s : Shelf c R P X k b A η L z)
variable [EvalAPI] [BookAPI]

omit [EvalAPI] [BookAPI] in
private theorem sumLB {ι : Type} [Fintype ι] {f : ι → ℝ} {x} (h : ∀ i, x ≤ f i) :
    Fintype.card ι * x ≤ ∑ i, f i := by
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

include s

variable {W}

theorem faced (h : Good c W k n a b d L z) (ha : a ≤ n) :
    Faced (dl c W P s.bn) (dh c W P s.bn) (stop c R P X s.bn)
      (W.low.low c R P ha) (W.high.high c R P h.dn) (leak R z) := by
  obtain ⟨F, frame, fee⟩ := s.frame
  have zp := s.nonneg
  have fl : F * (√P.rate + η*A) ≤ leak R z :=
    fee.trans (le_mul_of_one_le_left zp (one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_pow₀ (by simp))))
  constructor
  · unfold leak; positivity
  · intro x
    refine le_trans ?_ (mul_le_mul_of_nonneg_right fl dist_nonneg)
    exact (frame s.bn P s.cap s.eta _ (fun i => (W.lf i).square) _ x).1 h.lf
  · intro x
    rw [Fintype.sum_option, add_comm (pairing _ _)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right fl dist_nonneg)
    exact (frame s.bn P s.cap s.eta _ (fun i => (W.hf i).square) _ x).2 h.hf
  · rw [pairing_self, stop_energy, s.size, LT.width]
    simp only [dl, Fintype.sum_option, dh, leak]
    linear_combination (norm := (rw [← sub_nonneg]; ring_nf; positivity)) sumLB (fun i =>
      add_le_add (s.pair_back le_rfl s.bn (W.lf i))
        (sumLB (fun j => s.crossed le_rfl s.bn s.bn (h.both i j))))
  · rw [Fintype.sum_option]
    simp only [dh, pairing_comm _ (W.low.low c R P ha), leak]
    linear_combination (norm := (rw [← sub_nonneg]; ring_nf; positivity))
      sumLB (fun j => s.crossed h.ab ha s.bn (h.low j)) +
      s.pair_back h.ab ha W.low + s.pair_stop h.ab ha W.low
  · simp only [dl, leak]
    linear_combination (norm := (rw [← sub_nonneg]; ring_nf; positivity))
      sumLB (fun i => s.crossed le_rfl s.bn h.dn (h.high i)) +
      s.pair_stop_high h.bd h.dn W.high

end Shelf

abbrev Coop := W.low.ι × W.high.ι

def mass (s : Set (Coop W)) := rk (W.edge.lay.split.part s)

variable {W c} {P : Panel (Tape R n) C D}
variable {A L z : ℝ} {cut : Set (Coop W)}
variable [EvalAPI] [BookAPI]

/-- Rate times tile expansion cannot be too large throughout the test mass. -/
theorem Shelf.bound (s : Shelf c R P X k b A η L z)
    (h : Good c W k n a b d L z)
    (ha : a ≤ n)
    {τ : ℝ}
    (high : ∀ i ∈ cut, 0 < rk (W.edge.lay.split.block i) →
      τ ≤ P.rate * (Tile.word c ha).gain (Tile.word c h.dn) (W.edge.spot R n i)) :
    (2*(τ-z)) * mass W cut ≤
      fee η A (leak R z) := by
  let Y (i : Coop W) := (W.edge.lay.split.block i).obj
  choose r _ add using fun (i : Coop W) =>
    erase_add c R (P.book (Y i)) ha s.bn h.ab (W.low.g i.1)
  refine (s.faced h ha).bound
    (Paints.refines W.edge.fine W.low.fine W.edge.fst (s.cap.calm_low ..))
    (Paints.refines W.edge.fine W.high.fine W.edge.snd (s.cap.calm_high ..))
    (Paints.const W.edge.fine (s.cap.reading _))
    (z := fun i => (r i).point) ⟨s.cap.nonneg, fun i => s.cap.reading _⟩ add ?_
  intro i hi
  let x := P.book (Y i) (erase c R ha (W.low.g i.1)).negPoint
  let y := P.book (Y i) (glance c R h.dn (W.high.g i.2)).point
  let ℓ := P.book (Y i) (front c R s.bn).point
  change _ * len C (Y i) ≤ dist x y ^ 2 - dist (coneAdd x ℓ) (coneAdd y ℓ)^2
  have diff : dist (coneAdd x ℓ) (coneAdd y ℓ)^2 - dist x y ^ 2 = 2 * pairing x y :=
    front_drop c R _ ha s.bn h.dn h.ab h.bd _ _
  have m : pairing x y + len C (Y i) * (P.rate * (Tile.word c ha).gain (Tile.word c h.dn)
      (W.edge.spot R n i)) ≤ len C (Y i) * z :=
    (abs_le.mp (s.block h.ab ha h.dn _ _ _)).2
  have yp := (len C).nonneg (Y i)
  rcases yp.eq_or_lt with e|e
  · rw [← e] at m ⊢
    linear_combination diff + 2*m
  linear_combination diff + 2*m + 2*len C (Y i)*high i hi e

end Shop
end OAI.NumberTheory.Langlands.WeightMonodromy.LT
