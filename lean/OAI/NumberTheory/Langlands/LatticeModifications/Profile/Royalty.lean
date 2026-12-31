module

public import OAI.NumberTheory.Langlands.LatticeModifications.Profile.Pose.Play
public import OAI.NumberTheory.Langlands.LatticeModifications.Profile.Chart
public import OAI.NumberTheory.Langlands.LatticeModifications.MerPole
import Mathlib.Algebra.MvPolynomial.Nilpotent

/-!
# Uniform growth allowance for a polynomial chart
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Profile

set_option autoImplicit false

open Mosaic Module

variable {n : ℕ} {E : Type} {P : Profile n E} {a : Mosaic P.word}
  {A B R : Type} [CommRing A] [CommRing B] [CommRing R]


namespace Royalty

open Filter Real MvPolynomial

variable {I : Type}

structure Soft {S : Type} [NormedCommRing S] (v : P.VertexData S) (r : ℝ) : Prop where
  before (i) : (v.before i).Pole r
  first (i) : (v.before i).Balanced
  last : v.last.Pole r
  final : v.last.Balanced

set_option backward.isDefEq.respectTransparency.types false in
private def tab (x : I → Mat n A) : Mat n (I → A) where
  val i j k := (x k).val i j
  inv i j k := ((x k)⁻¹).val i j
  val_inv := by
    ext i j k
    simpa [Matrix.mul_apply, Matrix.one_apply, apply_ite, ite_apply] using
      congrArg (· i j) (Units.mul_inv (x k))
  inv_val := by
    ext i j k
    simpa [Matrix.mul_apply, Matrix.one_apply, apply_ite, ite_apply] using
      congrArg (· i j) (Units.inv_mul (x k))

private def grid (x : I → P.Pose a A) : P.Pose a (I → A) :=
  (fun b => tab (fun i => (x i).1 b),
   fun b => tab (fun i => (x i).2 b))

private lemma eval_grid (x : I → P.Pose a A) (i : I) :
    Pose.map (Pi.evalRingHom _ i) (grid x) = x i := rfl


private structure Task (A I : Type) [CommRing A] where
  S : Type
  [norm : NormedCommRing S]
  [ult : IsUltrametricDist S]
  fee : ℝ
  nn : 0 ≤ fee
  e : MvPolynomial I A →+* S
  cheap (i) : ‖e (X i)‖ ≤ exp fee
  stable (a : A) : ‖e (C a)‖ ≤ 1

attribute [local instance] Task.norm Task.ult

private theorem grows (p : MvPolynomial I A) :
    ∀ᶠ L : ℝ in atTop, ∀ d : Task A I, ‖d.e p‖ ≤ exp (L * d.fee) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    filter_upwards [eventually_ge_atTop 0] with L h d
    exact (d.stable a).trans (one_le_exp (mul_nonneg h d.nn))
  | add p q hp hq =>
    filter_upwards [hp, hq] with L hp hq d
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (hp d) (hq d))
  | mul_X p i ih =>
    obtain ⟨L,h⟩ := ih.exists
    filter_upwards [eventually_ge_atTop (L+1)] with M hm d
    refine le_trans ?_ (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hm d.nn))
    rw [map_mul, add_mul, one_mul, exp_add]
    exact (norm_mul_le ..).trans (mul_le_mul (h d) (d.cheap i) (norm_nonneg _) (exp_pos _).le)

private lemma balanced [IsReduced A] (g : Gauge n E (MvPolynomial I A)) (d : Task A I) :
    (Gauge.map d.e g).Balanced := by
  suffices h : ∀ g : Gauge n E (MvPolynomial I A), ∀ j,
      ‖(Gauge.matrix (Gauge.map d.e g) j).det‖ ≤ 1 from
    ⟨h g, by rw [← map_inv]; exact h _⟩
  intro g j
  have unit : IsUnit ((g j).val.det) := (g j).isUnit.map Matrix.detMonoidHom
  obtain ⟨a,_,h⟩ := isUnit_iff_eq_C_of_isReduced.mp unit
  change ‖(d.e.mapMatrix (g j).val).det‖ ≤ _
  rw [← d.e.map_det, h]
  exact d.stable a

variable [Fintype E]

private lemma half (g : Gauge n E (MvPolynomial I A)) :
    ∀ᶠ L : ℝ in atTop, ∀ d : Task A I,
      (Gauge.matrix (Gauge.map d.e g)).Pole (L * d.fee) := by
  filter_upwards [eventually_all.mpr fun e => eventually_all.mpr fun i =>
    eventually_all.mpr fun j => grows (Gauge.matrix g e i j)] with L h d e i j
  exact h e i j d

private lemma both (g : Gauge n E (MvPolynomial I A)) :
    ∀ᶠ L : ℝ in atTop, ∀ d : Task A I,
      (Gauge.map d.e g).Pole (L * d.fee) := by
  filter_upwards [half g, half g⁻¹] with L h k d
  exact ⟨h d, by rw [← map_inv]; exact k d⟩

private lemma vertex [IsReduced A] (v : P.VertexData (MvPolynomial I A)) :
    ∀ᶠ L : ℝ in atTop, ∀ d : Task A I,
      Soft (VertexData.map d.e v) (L * d.fee) := by
  filter_upwards [eventually_all.mpr fun j => both (v.before j), both v.last] with L h k d
  exact ⟨fun i => h i d, fun i => balanced _ d, k d, balanced _ d⟩


def Funds (W : Type) [CommRing W] (s : P.Chart a A) (L : ℝ) : Prop :=
  ∀ (f : A →+* W) (g : P.Pose a W) {S : Type} [NormedCommRing S] [IsUltrametricDist S]
    (k : W →+* S), (∀ w, ‖k w‖ ≤ 1) → ∀ r : ℝ, 0 ≤ r →
    ∀ x : s.I → S, (∀ i, ‖x i‖ ≤ exp r) →
      Soft (Pose.script s.levels (Pose.map k g * s.pose (k.comp f) x)) (L*r)

theorem funds (W : Type) [CommRing W] [IsReduced W] (s : P.Chart a A) :
    ∃ L > 0, Funds W s L := by
  let J := (A →+* W) × P.Pose a W
  let T := J → W
  let c : T →+* MvPolynomial s.I T := C
  let φ : A →+* T := RingHom.pi (fun j => j.1)
  let g : P.Pose a T := grid (fun j => j.2)
  let m := Pose.map c g * s.pose (c.comp φ) X
  obtain ⟨L,h,hL⟩ := ((vertex (Pose.script s.levels m)).and (eventually_gt_atTop 0)).exists
  refine ⟨L,hL,?_⟩
  intro f p S _ _ k hk r hr x hx
  let π : T →+* W := Pi.evalRingHom _ (⟨f,p⟩ : J)
  let e := eval₂Hom (k.comp π) x
  let d : Task T s.I :=
    { S := S
      fee := r
      nn := hr
      e := e
      cheap := by simpa [e] using hx
      stable := fun t => by simpa [e] using hk (π t) }
  have ce : e.comp c = k.comp π := by ext; simp [e,c]
  have xe : e ∘ X = x := by ext; simp [e]
  have ge : Pose.map π g = p := eval_grid _ _
  have pe : Pose.map e m = Pose.map k p * s.pose (k.comp f) x := by
    rw [show m = _ * _ from rfl, map_mul, s.map_pose, ← Pose.map_comp,
      ← RingHom.comp_assoc, ce, xe, Pose.map_comp k π, ge]
    rfl
  rw [← pe, ← Pose.script_map]
  exact h d

end Royalty

end OAI.NumberTheory.Langlands.LatticeModifications.Profile
