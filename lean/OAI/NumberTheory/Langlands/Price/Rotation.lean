module

public import OAI.NumberTheory.Langlands.Price.SumPrice
public import OAI.NumberTheory.Langlands.Price.Deformation.DeformationAPI
import OAI.NumberTheory.Langlands.Price.Compare
import OAI.NumberTheory.Langlands.Price.CompareBasic
import OAI.NumberTheory.Langlands.Price.Complete
import OAI.NumberTheory.Langlands.Price.Scale

/-!
# Rotating vertex weights from pointwise prices

P4 vertices:diagram. Instead of a single-score construction across
the whole weight spread, this proof uses deformation. Specifically,
the arc of radius d half-turns around 1, after scaling by cos(πd),
is in the ball of radius sin(πd) around 1.
-/

public section

namespace OAI.NumberTheory.Langlands.Price

open CategoryTheory Limits Real

variable {ι : Type} [Fintype ι] {C : TriCat.{0}} {D : ι → TriCat.{0}}

/-- The outcome of rotation from a pointwise price. -/
structure Rotation (P : Price C) (Q : ∀ i, Price (D i)) (F : ∀ i, C ⥤ D i)
    (β : ι → ℝ) (d : ℝ) (R : Price C) : Prop where
  point : P.SumPrice Q F
  nonneg : 0 ≤ d
  small : d < 1/2
  bound (i) : |β i| ≤ d
  disp : P.Disp R d
  complete : R.Complete
  charge (X) : R.Z X = ∑ i, ray (β i) * (Q i).Z ((F i).obj X)

variable {P R : Price C} {Q : ∀ i, Price (D i)} {F : ∀ i, C ⥤ D i}
  {β : ι → ℝ} {d : ℝ}

private lemma arc_disk {x : ℝ} (w : d < 1/2) (h : |x| ≤ d) :
    ‖(cos (π*d) : ℂ) * ray x - 1‖ ≤ sin (π*d) := by
  have hd : 0 ≤ d := (abs_nonneg _).trans h
  have c := cos_pi_mul_pos (by simpa [abs_of_nonneg hd] using w : |d| < _)
  refine le_of_sq_le_sq ?_ (sin_nonneg_of_nonneg_of_le_pi (by positivity)
    (mul_le_of_le_one_right pi_pos.le (by linarith)))
  rw [Complex.sq_norm, Complex.normSq_sub]
  simp [Complex.normSq_eq_norm_sq, ray_re, -Complex.ofReal_cos]
  nlinarith [mul_le_mul_of_nonneg_left (cos_pi_mul_le h (by linarith)) c.le,
    sin_sq_add_cos_sq (π*d)]

lemma SumPrice.exists_rotation [Deformation] (s : P.SumPrice Q F)
    (c : P.Complete) (hd : 0 ≤ d) (w : d < 1/2) (b : ∀ i, |β i| ≤ d) :
    ∃ R, Rotation P Q F β d R := by
  let k := cos (π*d)
  let ε := sin (π*d)
  have pos : 0 < k := cos_pi_mul_pos (by simpa [abs_of_nonneg hd] using w)
  have hε : 0 ≤ ε := sin_nonneg_of_nonneg_of_le_pi (by positivity)
    (mul_le_of_le_one_right pi_pos.le (by linarith))
  have he : ε < 1 := by
    dsimp [ε]
    dsimp [k] at pos
    nlinarith [sin_sq_add_cos_sq (π*d)]
  let W (X) := (k:ℂ) * ∑ i, ray (β i) * (Q i).Z ((F i).obj X)
  have wa : IsCharge W := by
    intro A X B t
    dsimp [W]
    simp_rw [fun i => (Q i).add (t.map (s.exact i)), mul_add,
      Finset.sum_add_distrib, mul_add]
  have err : P.Error W ε := by
    intro X
    dsimp [W]
    rw [Finset.mul_sum, s.charge, ← Finset.sum_sub_distrib, s.mass, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← mul_assoc, ← sub_one_mul, norm_mul]
    exact mul_le_mul (arc_disk w (b i)) ((Q i).norm_Z_le_mass _) (norm_nonneg _) hε
  obtain ⟨R,r,z,e⟩ := Deformation.exists_price P W ε c wa hε he err
  have ang : arcsin ε / π = d := by
    rw [arcsin_sin, mul_div_cancel_left₀ _ pi_pos.ne']
    · exact (neg_nonpos.mpr (by positivity)).trans (by positivity)
    · nlinarith [pi_pos]
  have disp := e.trans (R.disp_scale k⁻¹ 0)
  rw [ang, abs_zero, add_zero] at disp
  refine ⟨_,s,hd,w,b,disp,r.scale (by positivity) _,fun X => ?_⟩
  rw [R.scale_Z (by positivity), z]
  simp [W, pos.ne']

variable {p : ℝ} {X : C}

lemma Disp.isZero_overlap (h : R.Disp P 1) (a : R.High p X) (b : P.Low p X)
    (z : R.Z X = P.Z X) : IsZero X := by
  by_contra nz
  have s := R.hasAngles ⟨a,h.symm.low b⟩ nz
  have t := P.hasAngles ⟨h.high a, by simpa⟩ nz
  exact t.not_add_one (by simpa [z] using s)

/-- If the charges agree on cut pieces we can compare the cut tests. -/
lemma Disp.compare_cut (h : R.Disp P 1)
    (z : ∀ ⦃A B⦄, P.IsCut p A X B → R.Z A = P.Z A ∧ R.Z B = P.Z B) :
    (R.High p X → P.High p X) ∧ (R.Low p X → P.Low p X) := by
  have t := P.cut p X
  constructor
  · intro a
    exact t.high_iff.mpr <| h.isZero_overlap
      (R.high_right t.ext a (h.symm.high t.high) (by linarith)) t.low (z t).2
  · intro b
    exact t.low_iff.mpr <| h.symm.isZero_overlap t.high
      (R.low_left t.ext b (h.symm.low t.low) (by linarith)) (z t).1.symm

namespace Rotation

variable (h : Rotation P Q F β d R)
include h

private lemma pieces {R' : Price C} (e : P.Disp R' d) {A B}
    (t : R'.IsCut p A X B) (j) (z : IsZero ((F j).obj X)) :
    IsZero ((F j).obj A) ∧ IsZero ((F j).obj B) := by
  have a := h.point.high.mp (e.symm.high t.high) j
  have b := h.point.low.mp (e.symm.low t.low) j
  have u := (t.ext.map (h.point.exact j)).susp z
  have w := (Q j).isZero ((Q j).high_shift u a (by linarith [h.small])) b
  exact ⟨u.isZero_iff.mp w, w⟩

lemma single (i : ι) (z : ∀ j, j ≠ i → IsZero ((F j).obj X)) (p : ℝ) :
    (R.High p X ↔ (Q i).High (p-β i) ((F i).obj X)) ∧
    (R.Low p X ↔ (Q i).Low (p-β i) ((F i).obj X)) := by
  let S := P.scale 1 (β i)
  have charge (Y) (u : ∀ j, j ≠ i → IsZero ((F j).obj Y)) :
      R.Z Y = S.Z Y := by
    dsimp [S]
    rw [P.scale_Z zero_lt_one, Complex.ofReal_one, one_mul, h.point.charge, Finset.mul_sum, h.charge]
    apply Finset.sum_congr rfl
    intro j _
    by_cases e : j = i
    · subst j; rfl
    simp [(Q j).Z_zero (u j e)]
  have piecesZ {R'} (e : P.Disp R' d) {A B} (t : R'.IsCut p A X B) :
      R.Z A = S.Z A ∧ R.Z B = S.Z B :=
    ⟨charge _ (fun j w => (h.pieces e t j (z j w)).1),
      charge _ (fun j w => (h.pieces e t j (z j w)).2)⟩
  have sp : P.Disp S d := (P.disp_scale ..).mono (h.bound i)
  have rs := (h.disp.symm.trans sp).mono (by linarith [h.small] : d+d ≤ 1)
  obtain ⟨h₁,l₁⟩ := rs.compare_cut fun _ _ t => piecesZ sp t
  obtain ⟨h₂,l₂⟩ := rs.symm.compare_cut (p := p) (X := X) fun _ _ t =>
    ⟨(piecesZ h.disp t).1.symm,(piecesZ h.disp t).2.symm⟩
  rw [Iff.intro h₁ h₂, Iff.intro l₁ l₂]
  dsimp [S]
  rw [scale_high, scale_low, h.point.high, h.point.low]
  refine ⟨⟨(· i), ?_⟩, ⟨(· i), ?_⟩⟩
  · intro a j
    by_cases e : j = i
    · subst j; exact a
    · exact (Q j).high_zero _ (z j e)
  · intro b j
    by_cases e : j = i
    · subst j; exact b
    · exact (Q j).low_zero _ (z j e)

end Rotation
end OAI.NumberTheory.Langlands.Price
