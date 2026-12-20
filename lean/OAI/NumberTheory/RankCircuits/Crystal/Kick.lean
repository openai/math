module
public import OAI.NumberTheory.RankCircuits.Crystal.Tread

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal.Deck
open NSA Igneous ScaleSeq Growth

/-!
Two global test axes per target direction j. They decompose the effective
leg-column as αX+βY, with α/R through phase, β/S tiny. R X through
the target orthogonal direction, and S Y controlled, in physical scaling.
All internal.
-/

abbrev Dir := Legs ⟶ᵢ ℝˢ

namespace Kick

@[internal] def front (o : Dir) : Legs := if shoeScale⁻¹ ≤ |o 0| then 0 else 1
@[internal] def rear (o : Dir) : Legs := if shoeScale⁻¹ ≤ |o 0| then 1 else 0
@[internal] def flip (o : Dir) : ℤˢ := if o (front o) < 0 then -1 else 1

lemma front_rear (o) : front o ≠ rear o := by
  unfold front rear; split <;> standardize <;> decide

lemma cases_leg (o i) : i = front o ∨ i = rear o := by
  unfold front rear; split
  · exact legs_cases i
  · exact (legs_cases i).symm

lemma flip_sq (o) : flip o * flip o = 1 := by unfold flip; split <;> ring
lemma flip_abs (o) : |(flip o : ℝˢ)| = 1 := by unfold flip; split <;> push_cast <;> simp

/-- Axis multipliers for physical speed vector p. -/
@[internal] def run (p o : Dir) : ℝˢ := |o (front o)| / p (front o)
@[internal] def walk (p o : Dir) : ℝˢ := (p (rear o))⁻¹

@[internal] def X (p o : Dir) (i : Legs) : ℤˢ :=
  if i = front o then flip o
  else if front o = 0 then hfloor (o i / (p i * run p o)) else 0

@[internal] def Y (o : Dir) (i : Legs) : ℤˢ :=
  if i = front o then 0 else 1

abbrev OreV (b : FlareUp) := Legs ⟶ᵢ Ore b

variable {b : FlareUp}

@[internal] def pin (o) (v : OreV b) :=
  flip o • v (front o)
@[internal] def puff (p o) (v : OreV b) :=
  v (rear o) - X p o (rear o) • pin o v

@[internal] def α (o) (v : OreV b) := star (pin o v)
@[internal] def β (p o) (v : OreV b) := star (puff p o v)

lemma split (p o) (v : OreV b) (i) :
    star (v i) = X p o i • α o v + Y o i • β p o v := by
  have e : v i = X p o i • pin o v + Y o i • puff p o v := by
    rcases cases_leg o i with rfl | rfl
    · rw [X, ite_eq_left rfl, Y, ite_eq_left rfl, pin]
      have m := flip_sq o
      standardize with m
      rw [← mul_smul, m, one_smul, zero_smul, add_zero]
    · rw [Y, ite_eq_right (front_rear o).symm, puff]
      standardize; rw [one_smul, add_sub_cancel]
  rw [e, α, β]
  generalize X p o i = x; generalize Y o i = y
  generalize pin o v = a; generalize puff p o v = c
  standardize; simp

structure Pairing (P : ℝˢ) (p o : Dir) : Prop where
  orth : o 0 ^ 2 + o 1 ^ 2 = 1
  pos : ∀ i, 0 < p i
  shape : ∀ i, p i ≺ₐ[shearBase] 1 ∧ 1 ≼ₐ[P] p i
  order : p 1 ≺ₐ[shoeScale] p 0

namespace Pairing
variable {P : ℝˢ} {p o : Dir} (h : Pairing P p o)
include h

lemma col (i) : o i ≼ 1 := by
  rcases legs_cases i with rfl | rfl <;> trop [h.orth]

lemma pivot : 1 ≼ₐ[shoeScale] o (front o) := by
  unfold front; split
  · trop
  · trop [h.orth]

lemma run_bounds :
    1 ≤ run p o ∧ run p o ≼ₐ[P] 1 ∧
    1 ≼ₐ[shoeScale] p (front o) * run p o ∧ p (front o) * run p o ≼ 1 := by
  unfold run
  trop [h.col (front o), h.pivot, h.pos (front o), h.shape (front o)]

lemma walk_bounds :
    1 ≤ walk p o ∧ walk p o ≼ₐ[P] 1 := by
  unfold walk
  trop [h.pos (rear o), h.shape (rear o)]

lemma pivot_eq :
    p (front o) * run p o * flip o = o (front o) := by
  rw [run, mul_div_cancel₀ _ (h.pos _).ne', flip]
  split
  · rename_i t; simp [abs_of_neg t]
  · rename_i t; simp [abs_of_nonneg (not_lt.mp t)]

private lemma small_case (eq : front o = 0) :
    p (rear o) * run p o ≺ₐ[chink] 1 := by
  have z := h.run_bounds
  rw [eq] at z
  have k : rear o = 1 := ((cases_leg o 1).resolve_left (by rw [eq]; standardize; decide)).symm
  rw [k]
  trop [h.order]

omit h in
private lemma floor (x y : ℝˢ) (hy : 0 < y) : |y * hfloor (x/y) - x| ≤ y := by
  standardize with hy
  apply abs_le.mpr
  have h₁ := (le_div_iff₀ hy).mp (Int.floor_le (x/y))
  have h₂ := (div_lt_iff₀ hy).mp (Int.lt_floor_add_one (x/y))
  constructor <;> linarith

lemma run_X (i) : p i * run p o * X p o i =ₐ[chink] o i := by
  rcases cases_leg o i with rfl | rfl
  · rw [X, ite_eq_left rfl, h.pivot_eq]; trop
  · rw [X, ite_eq_right (front_rear o).symm]
    split
    · rename_i e
      have z := h.small_case e
      trop [floor (o (rear o)) (p (rear o) * run p o)
        (by trop [h.pos (rear o), h.run_bounds])]
    · rename_i e
      rw [hintCast_zero, mul_zero]
      unfold front at e
      unfold rear
      split
      · rename_i e'; exact (e (ite_eq_left e')).elim
      · trop

omit h in
lemma walk_Y (p o : Dir) (i) : p i * walk p o * Y o i ≼ 1 := by
  rcases cases_leg o i with rfl | rfl
  · rw [Y, ite_eq_left rfl, hintCast_zero]; trop
  · rw [Y, ite_eq_right (front_rear o).symm, hintCast_one, walk]; trop

lemma X_bounds (i) : (X p o i : ℝˢ) ≼ₐ[P] 1 := by
  trop [h.run_X i, h.run_bounds, h.shape i, h.col i]

omit h in
lemma Y_bounds (o i) : (Y o i : ℝˢ) ≼ 1 := by
  unfold Y; split <;> push_cast <;> trop

open scoped Foggy
variable {ξ : ℂˢ} {v : OreV b}

def Grazes (p o : Dir) (ξ : ℂˢ) (v : OreV b) :=
  ∀ i, NearSide shoeScale ((p i : ℂˢ) * coin (v i)) (ξ * o i)

lemma near_pin (t : Tinsel ξ) (n : Grazes p o ξ v) :
    NearSide chink (coin (pin o v) / run p o) ξ := by
  have nn := (NearSide.refl (r:=shoeScale) (x:=((flip o : ℝˢ):ℂˢ))
    (by trop [flip_abs o])).mul (n (front o))
  have id : (flip o : ℝˢ) * o (front o) = p (front o) * run p o := by
    have e : (flip o : ℝˢ) * flip o = 1 := by exact_mod_cast flip_sq o
    rw [← h.pivot_eq, mul_left_comm, e, mul_one]
  rw [mul_left_comm _ ξ, ← hcOfReal_mul _ (o _), id, hcOfReal_hintCast,
    mul_left_comm, ← coin_smul, ← pin] at nn
  have ne : (run p o : ℂˢ) ≠ 0 := by exact_mod_cast (show run p o ≠ 0 by trop [h.run_bounds])
  have nz := nn.2
  rw [← show ((p (front o) * run p o : ℝˢ):ℂˢ) * (coin (pin o v) / run p o - ξ)
      = ↑(p (front o)) * coin (pin o v) - ξ * ((p (front o)*run p o:ℝˢ):ℂˢ) by
    rw [hcOfReal_mul]; field_simp] at nz
  trop [h.run_bounds]

lemma puff_small (t : Tinsel ξ) (n : Grazes p o ξ v) :
    hnorm (coin (puff p o v) / (walk p o : ℂˢ)) ≺ₐ[chink] 1 := by
  let i := rear o
  have a : NearSide chink ((p i : ℂˢ) * coin (v i)) (ξ * o i) := by
    trop [n i, h.col i]
  have c : NearSide chink ((p i * run p o * X p o i : ℝˢ):ℂˢ) (o i) := by
    unfold NearSide; rw [← hcOfReal_sub]; trop [h.run_X i, h.col i]
  have k := a.add (((h.near_pin t n).mul c).neg)
  rw [add_neg_cancel] at k
  have ne : (run p o : ℂˢ) ≠ 0 := by exact_mod_cast (show run p o ≠ 0 by trop [h.run_bounds])
  rw [puff, coin_sub, coin_smul, walk, show ((p i)⁻¹ : ℝˢ) = 1 / p i by ring,
    hcOfReal_div, hcOfReal_one, one_div, div_inv_eq_mul]
  have kz := k.2
  rw [sub_zero, hcOfReal_mul, hcOfReal_mul, hcOfReal_hintCast,
    show coin (pin o v) / run p o * (p i * (run p o : ℂˢ) * X p o i) =
      (p i:ℂˢ) * (X p o i * coin (pin o v)) by field_simp,
    ← sub_eq_add_neg, ← mul_sub, mul_comm] at kz
  exact kz

omit h in
lemma bulk_star_div (x : Ore b) (z : ℝˢ) :
    (bulk (star x) : ℝˢ) / z^2 = hnorm (coin x / (z : ℂˢ)) ^ 2 := by
  standardize
  rw [norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Burst.size_star,
    Burst.size_real]

lemma bulk_α (t : Tinsel ξ) (n : Grazes p o ξ v) :
    (bulk (α o v) : ℝˢ) / run p o ^ 2 =ₐ[chink] 1 := by
  rw [α, bulk_star_div]
  let x : ℂˢ := coin (pin o v) / run p o
  have z : hnorm x =ₐ[chink] 1 := by
    trop +zetaDelta [h.near_pin t n, Foggy.diff x ξ]
  change hnorm x ^ 2 =ₐ[chink] 1
  trop +ring [(hnorm x - 1)*(hnorm x + 1)]

lemma bulk_β (t : Tinsel ξ) (n : Grazes p o ξ v) :
    (bulk (β p o v) : ℝˢ) / walk p o ^ 2 ≺ₐ[chink] 1 := by
  rw [β, bulk_star_div]; trop [h.puff_small t n]

end Pairing
end Kick

@[internal] def pace (E : EC.Env) (c d : Clocks) (j : Legs) : Dir :=
  ★[a := speed E c d 0 j, b := speed E c d 1 j](![a,b])

lemma pace_apply (E c d j i) : pace E c d j i = speed E c d i j := by
  standardize
  fin_cases i <;> rfl

@[internal] def oreCol {b} (X : OreM b) (j : Legs) : Kick.OreV b := ★(fun i => X i j)
lemma oreCol_apply {b} (X : OreM b) (j i) : oreCol X j i = X i j := by standardize; rfl

variable {f : Foot} {c d : Clocks} {z w u : ℝˢ} {b : FlareUp}

lemma Tour.pairing (t : Tour f c z d w) (E j) :
    Kick.Pairing (step E) (pace E c d j) (hcol (gait f c z d w) j) where
  orth := by rw [hcol_apply, hcol_apply]; exact t.fits.isO.col_sq j
  pos i := by rw [pace_apply]; exact speed_pos ..
  shape i := by rw [pace_apply]; exact t.room.speed_gap t.room' ..
  order := by rw [pace_apply, pace_apply]; exact t.room.speed_legs d E j

lemma Tour.grazes (t : Tour f c z d w) (h : Flashes b u) (E j) :
    Kick.Pairing.Grazes (pace E c d j) (hcol (gait f c z d w) j) (phase b u f j)
      (oreCol (hike E b u f z w) j) := by
  intro i
  rw [hcol_apply, oreCol_apply, pace_apply]
  exact t.near_hike h E i j

end OAI.NumberTheory.RankCircuits.Crystal.Deck
