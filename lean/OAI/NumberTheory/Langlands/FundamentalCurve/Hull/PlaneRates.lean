module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Wiring
public import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Directions

/-!
# Rates in real plane coordinates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Hull

open ED ED.Code Reactor Matrix

/-- Triple of the outer square of an integral vector. -/
def square (p : Dir) : Mat3 := ![(p 0 : ℝ)*p 0, (p 1 : ℝ)*p 1, (p 0 : ℝ)*p 1]

lemma stripe_rates {I : Type} (s : Stripe I (Fin 2)) (p : Dir)
    (hp : s.row = vp p) :
    RealEntries (-s.width) ∧
    numbers (-s.width) = - (s.d : ℝ)⁻¹ • square p := by
  constructor
  · intro i j
    simp [Stripe.width, hp, QuadraticAlgebra.im_smul]
  · ext i
    fin_cases i <;> simp [Stripe.width, hp, numbers, square, QuadraticAlgebra.re_smul]

private lemma center_entry {B : Mat} (sy : B.IsSymm) (i j) :
    (centerWidth B).val i j =
      ↑(- (B.det : ℚ)⁻¹ * B.adjugate i j : ℚ) := by
  have d : (mp B).det = (B.det : GaussRat) := by simp [det_fin_two]
  have a : (mp B).adjugate = mp B.adjugate := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two]
  rw [centerWidth_val sy, Matrix.inv_def, d, a]
  simp

lemma entries_det {B : Mat} (sy : B.IsSymm) :
    det3 (entries B) = B.det := by
  simp [det3, entries, det_fin_two, sy.apply 0 1, pow_two]

lemma entries_shift (N : ℤ) (M : Mat) :
    entries (frame N + M) = shift3 N (entries M) := by
  simp [entries, frame, shift3]

lemma center_rates {B : Mat} (sy : B.IsSymm) :
    RealEntries (centerWidth B) ∧
    numbers (centerWidth B) = - inv3 (entries B) := by
  constructor
  · intro i j
    rw [center_entry sy, QuadraticAlgebra.im_ratCast]
  · rw [inv3, entries_det sy, numbers]
    simp only [center_entry sy, QuadraticAlgebra.re_ratCast]
    ext i
    fin_cases i <;> simp [adjugate_fin_two, adj3, entries]

variable {I J : Type} [Fintype I] [Fintype J]
variable (c : Config I J) (B : Mat)

lemma real_rates (sy : B.IsSymm) (t : Stamp) :
    RealEntries ((rates c B).width t) := by
  cases t with
  | pos j =>
    exact (stripe_rates ((c.pos j).left B 0 1) (c.pos j).dir (by simp [Batch.left])).1
  | neg k =>
    exact (stripe_rates ((c.neg k).right B 0 1) (c.neg k).dir (by simp [Batch.right_row])).1
  | middle => exact (center_rates sy).1

variable [Division] [TorsionData] [Phases]
variable {c B}

lemma middle_offer (ok : c.OK B) :
    ((rates c B).count .middle : ℝ) = -det3 (entries B) ∧
    numbers ((rates c B).width .middle) = - inv3 (entries B) := by
  refine ⟨?_, (center_rates ok.ample.symm).2⟩
  rw [entries_det ok.ample.symm]
  have : 0 ≤ -B.det := neg_nonneg.mpr ok.ample.neg.le
  exact_mod_cast Int.toNat_of_nonneg this

/-- Price and multiplicity at a vertex. -/
def Vertex (r : Prices) (t : Stamp) (p : Dir) (u d : ℝ) : Prop :=
  (r.count t : ℝ) = u * d ∧ numbers (r.width t) = - d⁻¹ • square p

lemma plus_offer (ok : c.OK B) (j) :
    Vertex (rates c B) (.pos j) (c.pos j).dir (Fintype.card I)
      (deg B (c.pos j).dir) := by
  let s : Stripe I (Fin 2) := (c.pos j).left B 0 1
  refine ⟨?_, (stripe_rates s (c.pos j).dir (by simp [s, Batch.left])).2⟩
  change ↑(Fintype.card I * s.d.toNat) = _ * (s.d : ℝ)
  have : 0 ≤ s.d := ((ok.pos j).left_good _ _).1.le
  rw [Nat.cast_mul]
  congr 1
  exact_mod_cast Int.toNat_of_nonneg this

lemma minus_offer (ok : c.OK B) (k) :
    Vertex (rates c B) (.neg k) (c.neg k).dir (Fintype.card I)
      (Fintype.card J + (deg B (c.neg k).dir : ℝ)) := by
  let s : Stripe I (Fin 2) := (c.neg k).right B 0 1
  have d : (s.d : ℝ) = Fintype.card J + (deg B (c.neg k).dir : ℝ) := by
    simp [s, Batch.right_d]
  rw [← d]
  refine ⟨?_, (stripe_rates s (c.neg k).dir (by simp [s, Batch.right_row])).2⟩
  change ↑(Fintype.card I * s.d.toNat) = _ * (s.d : ℝ)
  have : 0 ≤ s.d := ((ok.neg k).right_good _ _).1.le
  rw [Nat.cast_mul]
  congr 1
  exact_mod_cast Int.toNat_of_nonneg this

end OAI.NumberTheory.Langlands.FundamentalCurve.Hull
