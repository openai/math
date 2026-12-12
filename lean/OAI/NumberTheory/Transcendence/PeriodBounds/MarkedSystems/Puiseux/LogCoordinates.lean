module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.Setting
public import OAI.NumberTheory.Transcendence.AffineSol
public import Mathlib.RingTheory.Etale.Basic
import OAI.NumberTheory.Transcendence.Curves.Cover.Analytic
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting

/-!
# Finite fibers and logarithmic coordinates on the punctured disk
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux

open scoped Real

variable {T A B : Type} [TopologicalSpace T] [CommRing A] [CommRing B]

private def mastSpot (x : A →+* ℂ) : Sol (algebraMap ℤ ℂ) A :=
  ⟨x, DFunLike.congr_fun (Subsingleton.elim (x.comp (algebraMap ℤ A)) _)⟩

public lemma unique_family [PreconnectedSpace T]
    [Algebra A B] [Algebra.Etale A B] [Module.Finite A B]
    {x : T → A →+* ℂ} {p q : ∀ t, Sol (x t) B}
    (hp : ∀ b, Continuous (fun t => p t b))
    (hq : ∀ b, Continuous (fun t => q t b))
    (s : T) (hs : p s = q s) :
    p = q := by
  have eq : (fun t => mastSpot (p t).toRingHom) = (fun t => mastSpot (q t).toRingHom) :=
    (Sol.isCoveringMap_restrict A).eq_of_comp_eq
      ((Sol.continuous_iff _).mpr hp) ((Sol.continuous_iff _).mpr hq)
      (funext fun t => Sol.ext fun a => ((p t).commutes a).trans ((q t).commutes a).symm)
      s (by rw [hs])
  funext t
  have h := DFunLike.congr_fun (congrFun eq t)
  exact Sol.ext h

private lemma pi_ne : (2 * π * Complex.I : ℂ) ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
    Complex.I_ne_zero

private lemma cov :
    IsCoveringMap (fun z : ℂ => (⟨_,q_ne z⟩ : { u : ℂ // u ≠ 0 })) :=
  Complex.isCoveringMap_exp.comp_homeomorph (Homeomorph.mulLeft₀ _ pi_ne)

public lemma lift_q (w : C(unitInterval, ℂ)) (hw : ∀ t, w t ≠ 0)
    (z₀ : ℂ) (hz : q z₀ = w 0) :
    ∃! z : C(unitInterval, ℂ), z 0 = z₀ ∧ ∀ t, q (z t) = w t := by
  refine ⟨cov.liftPath ⟨_, w.continuous.subtype_mk hw⟩ z₀ (Subtype.ext hz.symm),
    ⟨cov.liftPath_zero .., fun t => congrArg Subtype.val (congrFun (cov.liftPath_lifts ..) t)⟩,
    fun _ h => (cov.eq_liftPath_iff' _).mpr ⟨funext (fun t => Subtype.ext (h.2 t)),h.1⟩⟩

public lemma q_mod_int (z w : ℂ) :
    q z = q w ↔ ∃ n : ℤ, z = w + n := by
  rw [q,q,Complex.exp_eq_exp_iff_exists_int]
  exact exists_congr fun n => by rw [mul_comm (n : ℂ), ← mul_add, mul_right_inj' pi_ne]

public lemma positive_turn (z : ℂ) :
    Continuous (fun t : unitInterval => z + (t.val : ℂ)) ∧
    ∀ t : unitInterval,
      q (z + (t.val : ℂ)) = q z * Complex.exp (2 * π * Complex.I * t.val) ∧
      ‖q (z + (t.val : ℂ))‖ = ‖q z‖ := by
  exact ⟨by fun_prop, fun t => ⟨q_add _ _, by simp [norm_q]⟩⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux
