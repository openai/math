module

public import OAI.NumberTheory.Langlands.Price.Fly
import Mathlib.Analysis.Calculus.Deriv.Comp
public import OAI.NumberTheory.Langlands.Price.Expansion

/-!
# Pulling back by an affine function; polynomial jets
-/

public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Price

open Filter Topology Set Polynomial Expansion

variable {C : TriCat.{0}} {P : ℂ → Price C} {z a b : ℂ} {s t : Set ℂ}
  {F : C → ℂ[X]} {D : ℕ}

lemma PolyOn.toGerm (h : PolyOn P s F D) (hz : s ∈ 𝓝 z) : Germ P z :=
  ⟨_,hz,h.holoOn⟩

lemma IsPolyOn.toGerm (h : IsPolyOn P s D) (hz : s ∈ 𝓝 z) : Germ P z :=
  let ⟨_,h⟩ := h; h.toGerm hz

lemma PolyOn.eval_jet (h : PolyOn P s F D) (hz : s ∈ 𝓝 z) (X : C) :
    (derivative (F X)).eval z = jet P z X := by
  rw [← (F X).deriv]
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [hz] with w hw
  exact h.eval hw X

lemma PolyOn.affine (h : PolyOn P s F D) (m : MapsTo (fun x => a+b*x) t s) :
    PolyOn (fun x => P (a+b*x)) t (fun X => pull a b (F X)) D where
  continuousOn := h.continuousOn.comp (by fun_prop) m
  eval := fun _ i X => by rw [Expansion.eval, h.eval (m i)]
  deg X := (Expansion.deg ..).trans (h.deg X)


lemma Germ.affine_jet (h : Germ P (a+b*z)) (X : C) :
    jet (fun x => P (a+b*x)) z X = b * jet P (a+b*z) X := by
  have d := ((h.hasDeriv X).scomp z (((hasDerivAt_id' z).const_mul b).const_add a)).deriv
  simpa only [mul_one] using! d

lemma Germ.affine_velocities (h : Germ P (a+b*z)) :
    velocities (fun x => P (a+b*x)) z = (b * ·) '' velocities P (a+b*z) := by
  ext v
  constructor
  · rintro ⟨X,m,e⟩
    obtain ⟨w,hw,d⟩ := Germ.tangentVelocity (P := P) m
    rw [_root_.funext h.affine_jet,tangent_mul,d,mul_left_comm] at e
    exact ⟨w,hw,mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr m.ne') e⟩
  · rintro ⟨w,⟨X,m,d⟩,rfl⟩
    exact ⟨X,m,by rw [_root_.funext h.affine_jet,tangent_mul,d,mul_left_comm]⟩

end OAI.NumberTheory.Langlands.Price
