module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Lift.LiftPlacard
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Glue

/-!
Unshifted A chart input. Its Euler accounting against the B input.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open Var
open scoped Ac

open Entangle AlignCal
open scoped Matrix.Norms.Elementwise
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable [Measured C] [LengthComplete C]
variable {S : Stage M N C} {w : Ctx Noise} {σ J : Type} [Fintype σ] [Fintype J]
variable {X : σ → C} {r : Roots S w X}

structure Shuttle (r : Roots S w X) (J : Type) [Fintype J] where
  a : Chart (Sb (bipro X)) J
  ξ : Test J →ₗ[ℝ] M.Sq w.pos

namespace Shuttle

abbrev coeff (M : ModeAlg) := ![M.a⁻¹,1]

variable (H : Shuttle r J)

def slope (b : σ) : Test J →ₗ[ℝ] ℝ :=
  (M.eval ((r.mat b).mean M)).comp H.ξ

structure Ready (i : w.pos ↪ J) : Prop where
  sym x : H.ξ (Entangle.sym x) = H.ξ x
  only x : H.ξ (focus 0 x) = H.ξ x
  pd {x} : x ∈ interior (tests J) → M.PD (H.ξ x)
  square v : H.ξ (probe 0 v) = M.square (fun j => v (i j) • 1)
  reg : H.a.reg = r.Regular
  price u x : H.a.deg u x = M.eval (r.g u) (H.ξ x)
  closed : H.a.Closed
  ax : AX H.a (coeff M) (Lift.due (coeff M) X H.slope)
  sectors : H.a.Sectors H.slope
  semi : H.a.Semi H.slope

variable (R : RawB r.sheet J)

def total (b : σ) : Test J →ₗ[ℝ] ℝ := H.slope b + R.slope b

def e := Lift.due (coeff M) X (total H R)

def core := Lift.sign (coeff M) X (total H R) (H.a.plus R.b)

private lemma cross_agree {κ : Fin 2 → ℝ} {f g : Form (Test J)}
    (h : ∀ x y, f (focus 0 x) (focus 0 y) = g (focus 0 x) (focus 0 y)) (x y : Test J) :
    cross κ f (focus 0 x) (focus 0 y) = cross κ g (focus 0 x) (focus 0 y) := by
  let p x y := cross κ f (focus 0 x) (focus 0 y) = cross κ g (focus 0 x) (focus 0 y)
  suffices p (sym x) (sym y) by
    simpa only [p,focus_sym,sees_cross κ _ _ _,(sees_cross κ _).right] using this
  apply test_induction (p := fun x => p x (sym y))
  · unfold p
    intro _ _ h1 h2
    rw [map_sub,Form.sub1,Form.sub1,h1,h2]
  intro a x
  apply test_induction (p := fun y => p (probe a x) y)
  · unfold p
    intro _ _ h1 h2
    rw [map_sub,Form.sub2,Form.sub2,h1,h2]
  intro b y
  unfold p
  by_cases ha : 0 = a; swap
  · simp [focus_probe_of_ne ha]
  by_cases hb : 0 = b; swap
  · simp [focus_probe_of_ne hb]
  subst a; subst b
  have := h (mix 0 x y) (mix 0 x y)
  simp only [focus_mix] at this
  simp [this]

private lemma cross_zero (κ : Fin 2 → ℝ) (f : Form (Test J))
    (x : Test J) (y : J → ℝ) :
    cross κ f (focus 0 x) (probe 1 y) = 0 := by
  suffices cross κ f (focus 0 (sym x)) (probe 1 y) = 0 by
    simpa only [focus_sym,sees_cross κ _ _ _] using this
  apply test_induction (p := fun x => cross κ f (focus 0 x) (probe 1 y) = 0)
  · intro _ _ h1 h2; rw [map_sub,Form.sub1,h1,h2,sub_self]
  · intro a x
    by_cases ha : 0 = a
    · subst a; simp
    · simp [focus_probe_of_ne ha]

namespace Ready

variable {H R} {i : w.pos ↪ J} (h : H.Ready i) (v : R.Valid)
include h

lemma onlyA : H.a.Only 0 := by
  intro _ _ x
  rw [h.price,h.price,h.only]

include v

set_option backward.isDefEq.respectTransparency.types false in
lemma total_sym b x : H.total R b (Entangle.sym x) = H.total R b x := by
  simp [total,slope,h.sym,v.sees]

lemma total_a b x : H.total R b (focus 0 x) = H.slope b x := by
  erw [total,LinearMap.add_apply,← v.only]
  simp [focus_focus_of_ne (by decide : (1:Fin 2) ≠ 0),slope,h.only]

set_option backward.isDefEq.respectTransparency.types false in
lemma total_b b x : H.total R b (focus 1 x) = R.slope b x := by
  have z : H.ξ (focus 1 x) = 0 := by rw [← h.only,focus_focus_of_ne (by decide),map_zero]
  simp [total,slope,z,v.only]

lemma pure (x y : Test J) :
    H.e R (focus 0 x) (focus 0 y) =
      Lift.due (coeff M) X H.slope (focus 0 x) (focus 0 y) := by
  have g : ∀ u w', Lift.cov X (H.total R) (focus 0 u) (focus 0 w') =
      Lift.cov X H.slope (focus 0 u) (focus 0 w') := by
    intros; simp [Lift.cov_apply,h.total_a v,slope,h.only]
  simp [e,Lift.due,g,cross_agree g]

variable [TensorRightExact C] (hr : r.Valid)
include hr

lemma mixed (x : Test J) (y : J → ℤ) :
    H.e R (focus 0 x) (probeB y) =
      ∑ b, rk (r.sheet.sector b) *
        (M.eval (r.sheet.mean b) (H.ξ x) * R.slope b (probeB y)) := by
  rw [e,Lift.due,Form.sub_app,probeB,cross_zero,sub_zero,Lift.cov_apply]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  have zb y : H.total R b (probe 1 y) = R.slope b (probe 1 y) := by
    simpa using h.total_b v b (probe 1 y)
  rw [hr.rk_sector,h.total_a v,zb]
  rfl

lemma block : BlockB R.b R.D (coeff M) (H.e R) := by
  apply v.block _ _ rfl
  intro x y
  have k : coeff M 1 = 1 := rfl
  simp only [e,Lift.due,Form.sub_app,probeB,cross_probe,ite_true,k,one_mul,Lift.cov_apply]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  have zb z : H.total R b (probe 1 z) = R.slope b (probe 1 z) := by
    simpa using h.total_b v b (probe 1 z)
  have zm y z : H.total R b (mix 1 y z) = R.slope b (mix 1 y z) := by
    simpa using h.total_b v b (mix 1 y z)
  rw [hr.rk_sector]
  simp [zb,zm,mixedB,k,sq,mul_sub]
