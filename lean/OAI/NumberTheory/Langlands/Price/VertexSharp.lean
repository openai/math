module

public import OAI.NumberTheory.Langlands.Price.Rotation
public import OAI.NumberTheory.Langlands.Price.ScoreAPI
public import OAI.NumberTheory.Langlands.Price.TangentDef
import OAI.NumberTheory.Langlands.Price.Deform
import OAI.NumberTheory.Langlands.Price.Tangent
import OAI.NumberTheory.Langlands.Price.Scale
import OAI.NumberTheory.Langlands.Price.Compare

/-!
# Sharp mass estimates for deformations and rotations

The tangent does most of the work. For the rotation lower bound, evaluate
the tangent of the total charge in the pointwise price. For the upper bound,
evaluate it in the rotated price, using the tangent bound for the map to
each vertex.
-/

public section

namespace OAI.NumberTheory.Langlands.Price

open Real CategoryTheory

variable {C : TriCat} {P : Price C}

theorem deformation [ScoreAPI] : Deformation := by
  apply deform_aux
  intro C P Q ε _ d e X
  have h : P.BddCharge Q.Z :=
    .of_bound (K := 1+ε) Q.isCharge fun Y => by
      have k := norm_add_le (Q.Z Y - P.Z Y) (P.Z Y)
      rw [sub_add_cancel] at k
      linarith [e Y,P.norm_Z_le_mass Y]
  have a := d.tangent_le le_rfl h X
  have b := (h.sub P.bddCharge).norm_tangent_le e X
  rw [h.tangent_sub P.bddCharge,P.tangent_Z] at b
  have c := (abs_le.mp (Complex.abs_re_le_norm (P.tangent Q.Z X - P.mass X))).1
  rw [Complex.sub_re,Complex.ofReal_re] at c
  linarith

section Sum

variable {ι : Type*} {W : ι → C → ℂ}

lemma bddCharge_zero (P : Price C) : P.BddCharge (fun _ => (0 : ℂ)) := by
  simpa using P.bddCharge.mul 0

lemma tangent_zero (P : Price C) (X) : P.tangent (fun _ => 0) X = 0 := by
  simpa using P.tangent_mul 0 P.Z X

lemma bddCharge_sum (h : ∀ i, P.BddCharge (W i)) (s : Finset ι) :
    P.BddCharge (fun X => ∑ i ∈ s, W i X) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using P.bddCharge_zero
  | insert _ _ n ht => simp_rw [Finset.sum_insert n]; exact (h _).add ht

lemma tangent_sum (h : ∀ i, P.BddCharge (W i)) (s : Finset ι) (X) :
    P.tangent (fun Y => ∑ i ∈ s, W i Y) X = ∑ i ∈ s, P.tangent (W i) X := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tangent_zero]
  | insert _ _ n ht =>
    simp_rw [Finset.sum_insert n]
    rw [(h _).tangent_add (bddCharge_sum h _), ht]

end Sum

lemma Strict.tangent {D : TriCat} {Q : Price D} {F : C ⥤ D}
    (h : P.Strict Q F 0) (ex : TriCat.Exact F) {W : D → ℂ} (w : IsCharge W) (X : C) :
    P.tangent (fun Y => W (F.obj Y)) X = Q.tangent W (F.obj X) := by
  have k (p Y) : Q.IsCut p (F.obj (P.upper p Y)) (F.obj Y) (F.obj (P.lower p Y)) :=
    ⟨by simpa using h.high (P.upper_high p Y),
      by simpa using h.low (P.lower_low p Y), (P.cut _ _).ext.map ex⟩
  have r (p q) : W (Q.piece p q (F.obj X)) = W (F.obj (P.piece p q X)) :=
    w.iso ((Q.lower_iso q (k p X).upper.some).some ≪≫ (k q _).lower.some)
  rw [tangent_eq_integral,tangent_eq_integral]
  simp_rw [r]

variable {ι : Type} [Fintype ι] {D : ι → TriCat} {F : ∀ i, C ⥤ D i}

lemma mass_le_sum (Q : ∀ i, Price (D i))
    (ex : ∀ i, TriCat.Exact (F i)) (s : ∀ i, P.Sends (Q i) (F i) 1)
    (b : ∀ i, P.BddCharge (fun X => (Q i).Z ((F i).obj X)))
    (z : ∀ X, P.Z X = ∑ i, (Q i).Z ((F i).obj X)) (X : C) :
    P.mass X ≤ ∑ i, (Q i).mass ((F i).obj X) := by
  have e := P.tangent_Z X
  rw [funext z,tangent_sum b] at e
  rw [← Complex.ofReal_re (P.mass X), ← e, Complex.re_sum]
  exact Finset.sum_le_sum fun i _ => (s i).tangent_le le_rfl (ex i) (b i) X

lemma bddCharge_of_mass {E : TriCat} {Q : Price E} {G : C ⥤ E}
    (ex : TriCat.Exact G) {k} (w : ∀ X, Q.mass (G.obj X) ≤ k * P.mass X) :
    P.BddCharge (fun X => Q.Z (G.obj X)) :=
  .of_bound (fun _ _ _ t => Q.add (t.map ex)) (fun X => (Q.norm_Z_le_mass _).trans (w X))

namespace Rotation

variable {R : Price C} {Q : ∀ i, Price (D i)}
  {β : ι → ℝ} {d : ℝ} (h : Rotation P Q F β d R)

include h

lemma mass_ge (X : C) : cos (π*d) * P.mass X ≤ R.mass X := by
  have b (i) : P.BddCharge (fun Y => ray (β i) * (Q i).Z ((F i).obj Y)) :=
    BddCharge.mul (bddCharge_of_mass (h.point.exact i) (k := 1)
      (fun Y => by rw [one_mul]; exact h.point.mass_le i Y)) _
  have w := h.small
  have l := h.disp.tangent_le (by linarith) (by rw [funext h.charge]; exact bddCharge_sum b _) X
  refine le_trans ?_ l
  rw [h.point.mass, Finset.mul_sum, funext h.charge, tangent_sum b, Complex.re_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [tangent_mul,(h.point.strict i).tangent (h.point.exact i) (Q i).isCharge,tangent_Z,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,ray_re]
  exact mul_le_mul_of_nonneg_right (cos_pi_mul_le (h.bound i) (by linarith)) ((Q i).mass_nonneg _)

lemma mass_le (X : C) : R.mass X ≤ P.mass X := by
  have pos := cos_pi_mul_pos (by rw [abs_of_nonneg h.nonneg]; exact h.small : |d| < _)
  let A i := (Q i).scale 1 (β i)
  have m (i Y) : (A i).mass Y = (Q i).mass Y :=
    ((Q i).scale_mass one_pos _ Y).trans (one_mul _)
  rw [h.point.mass]
  simp_rw [← m]
  apply mass_le_sum A h.point.exact
  · intro i
    exact (((h.disp.symm.strict.trans (h.point.strict i)).trans
      ((Q i).disp_scale 1 (β i)).strict).mono (by linarith [h.small,h.bound i])).sends
  · intro i
    refine bddCharge_of_mass (h.point.exact i) (k := (cos (π*d))⁻¹) (fun Y => ?_)
    rw [m]
    exact (h.point.mass_le i Y).trans ((le_inv_mul_iff₀ pos).mpr (h.mass_ge Y))
  · intro Y
    rw [h.charge]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [A,(Q i).scale_Z one_pos]

end Rotation
end OAI.NumberTheory.Langlands.Price
