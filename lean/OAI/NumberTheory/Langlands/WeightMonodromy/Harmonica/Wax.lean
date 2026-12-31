module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica.Booth
public import OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica.Dispersion
import OAI.NumberTheory.Langlands.Book.Book
import OAI.NumberTheory.Langlands.CAT0Sector
import OAI.NumberTheory.Langlands.ScoreCAT

/-!
# Energy budget and final slack
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica

open Real _root_.Filter

@[expose] public section

open Panel

variable {Ω : Type} [Finite Ω] [Nonempty Ω]
variable {C D : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]
  [Abel D] [Measured D] [LengthComplete D]
variable {P : Panel Ω C D} {X : C} {A η : ℝ}
variable {ι : Type} [Fintype ι] {L : Layout X ι}


def ambient (P : Panel Ω C D) (X : C) : Flag P X :=
  P.book X (BookPoint.const 1)

def dark (P : Panel Ω C D) (X : C) : Flag P X :=
  P.book X (BookPoint.const (-1))

section

variable {Y : Type} [MetricSpace Y] [Zero Y] [CAT0Cone Y] (B : Book Ω Y)
local notation "F" => BookPoint.const 1
local notation "N" => BookPoint.const (-1)

omit [Nonempty Ω] in
private lemma cancel : (F : BookPoint Ω).shift (-1) = 0 := by
  rw [← Reading.point_top]
  exact Reading.negPoint_top

omit [Nonempty Ω] in
lemma negative (z : BookPoint Ω) :
    pairing (B N) (B z) = -(pairing (B F) (B z)) := by
  have t := B.pairing_shift F (-1) z
  rw [cancel, Book.map_zero, zero_pairing] at t
  linarith

lemma positive (r : Reading Ω) :
    pairing (B N) (B r.point) + pairing (B N) (B N) = B.rate * r.negPoint.energy := by
  rw [negative, negative, pairing_comm (B F) (B N), negative, neg_neg, ← Reading.point_top,
    pairing_comm _ (B r.point), Book.pairing_of_le _ le_top, Book.pairing_of_le _ le_rfl,
    Reading.energy_negPoint]
  have m := Reading.energy_negPoint (⊤ : Reading Ω)
  rw [Reading.negPoint_top, BookPoint.energy_zero] at m
  rw [← sub_eq_zero.mp m.symm]
  ring

omit [LengthComplete C] [Nonempty Ω] in
lemma opposite : ConeOpposite (ambient P X) (dark P X) := by
  unfold ambient dark ConeOpposite
  rw [← Book.map_shift, cancel, Book.map_zero]

lemma oneCheap : Cheap (F : BookPoint Ω) := by rw [← Reading.point_top]; exact cheap_point _

lemma darkCheap : Cheap (N : BookPoint Ω) := by rw [← Reading.negPoint_bot]; exact cheap_neg _

end

namespace Booth

variable [BookAPI] [EvalAPI]
variable (b : Booth P X A η) (h : L.Fine η)
variable {r : ι → Reading Ω} {u : Flag P X}
variable (s : Shot P A η L (fun i => (r i).point) u)
include b h s

lemma slit_le : slit (ambient P X) (dark P X) u ≤ 2 * hiss A η := by
  unfold slit ambient dark
  have t := b.hear h s (b.constant h oneCheap) (b.constant h darkCheap)
    (le_refl 0) (le_refl 0) (fun i => by
      dsimp only
      rw [pairing_comm, pairing_comm _ (P.book _ (BookPoint.const (-1))), negative]
      simp)
  linarith

lemma income (unit : ∀ i, P.rate * (r i).negPoint.energy = 1) :
    1 - (η^4 + 2*hiss A η) ≤ pairing (dark P X) u + pairing (dark P X) (dark P X) := by
  have t := b.constant h darkCheap
  simpa [dark] using b.hear h t s t zero_le_one (le_refl 0) fun i => by
    dsimp only
    rw [positive, book_rate, mul_assoc, unit]
    simp

lemma face (unit : ∀ i, P.rate * (r i).negPoint.energy = 1) :
    dist u (ambient P X) ≤ √2 + 3 * noise A η := by
  simpa [ambient] using b.listen h s (b.constant h oneCheap) 1 zero_le_one (fun i Y => by
    rw [← Reading.point_top, ← Book.dist_negPoint, Reading.negPoint_top, Book.map_zero,
      Book.dist_zero_sq, book_rate, mul_assoc, unit])

lemma exchange (z p : Reading Ω)
    (add : ∀ i Y, coneAdd (P.book Y (r i).negPoint) (P.book Y z.point) = P.book Y p.point) :
    dist (coneAdd (coneAdd u (dark P X)) (P.book X z.point)) (P.book X p.point) ≤
      8 * noise A η := by
  have n := b.straight h (x := fun i => (r i).negPoint) (fun _ => cheap_neg _)
  have d := b.add h s (b.constant h darkCheap) n (fun i Y => (Book.map_shift ..).symm)
  have d₂ := b.add h n (b.constant h (cheap_point z)) (b.constant h (cheap_point p)) add
  unfold dark
  exact (dist_triangle ..).trans ((add_le_add ((dist_coneAdd_le ..).trans
    (add_le_add d (dist_self _).le)) d₂).trans (by linarith))

end Booth

lemma slack_sum {Y : Type*} [MetricSpace Y] [Zero Y] [CAT0Cone Y] {m : ℕ}
    (x p : Fin (m^2) → Y) (z : Y) (size : dist z 0 ≤ m)
    (miss : ∀ i, dist (coneAdd (x i) z) (p i) ≤ 1/m)
    (balance : ∀ y, ∑ i, pairing (p i) y ≤ ((m:ℝ)^2 - 1) * pairing z y)
    (y : Y) :
    ∑ i, pairing (x i) y ≤ 2 * m * dist y 0 := by
  have t i : pairing (x i) y + pairing z y - pairing (p i) y ≤ 1/m * dist y 0 :=
    (sub_le_sub_right (pairing_coneAdd_ge ..) _).trans
      ((abs_le.mp (abs_pairing_sub_le ..)).2.trans
        (mul_le_mul_of_nonneg_right (miss i) dist_nonneg))
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => t i)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_pow,
    ← mul_assoc _ (1/_), show (m:ℝ)^2 * (1/m) = m by
      by_cases h : (m:ℝ) = 0
      · simp [h]
      field_simp] at sum
  have sz := mul_le_mul_of_nonneg_right size (show 0 ≤ dist y 0 from dist_nonneg)
  linear_combination sum + balance y + sz + (abs_le.mp (abs_pairing_le z y)).1

end
end OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica
