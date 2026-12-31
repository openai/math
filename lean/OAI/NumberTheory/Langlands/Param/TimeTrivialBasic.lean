module

public import OAI.NumberTheory.Langlands.Param.TimeTrivial
public import OAI.NumberTheory.Langlands.Param.FactorDefs
import OAI.NumberTheory.Langlands.Param.Semisimple
import OAI.NumberTheory.Langlands.FRep.Char
import OAI.NumberTheory.Langlands.FRep.FRepSimple
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Time-triviality: operations and determinant criterion
-/

public section

namespace OAI.NumberTheory.Langlands.Param

variable {G : Type*} [Group G] [TopologicalSpace G]
  {P Q : Param (TimeGroup G)}

open ContinuousMonoidHom

@[simp] theorem timeTrivial_zero : (0 : Param (TimeGroup G)).TimeTrivial :=
  fun _ _ => rfl

@[simp] theorem timeTrivial_one : (1 : Param (TimeGroup G)).TimeTrivial :=
  fun _ _ => rfl

theorem TimeTrivial.add (h : P.TimeTrivial) (h' : Q.TimeTrivial) : (P+Q).TimeTrivial := by
  intro t g
  rw [char_add, Pi.add_apply, Pi.add_apply, h t, h' t]

theorem TimeTrivial.mul (h : P.TimeTrivial) (h' : Q.TimeTrivial) : (P*Q).TimeTrivial := by
  intro t g
  rw [char_mul, Pi.mul_apply, Pi.mul_apply, h t, h' t]

theorem TimeTrivial.dual [ContinuousInv G] (h : P.TimeTrivial) : P.dual.TimeTrivial := by
  intro t g
  rw [char_dual, char_dual]
  simpa using h t⁻¹ g⁻¹

theorem timeTrivial_of_rep (h : ∀ t, P.rep.ρ (t, 1) = 1) : P.TimeTrivial := by
  intro t g
  rw [← char_rep]
  change LinearMap.trace _ _ _ = LinearMap.trace _ _ _
  rw [show (t,g) = (t,(1:G))*(1,g) by simp, map_mul, h, one_mul]


theorem TimeTrivial.rep_aux (h : P.TimeTrivial)
    (X : FRep ℂ (TimeGroup G)) (hx : X.Semisimple) (hchar : X.char = P.char)
    (t : Multiplicative ℝ) : X.ρ (t,1) = 1 := by
  let f := (snd (Multiplicative ℝ) G).toMonoidHom
  let Q := P.comp (inr ..)
  let Y := Q.rep.comp f
  have hy : Y.Semisimple :=
    Q.semisimple_rep.comp_of_surjective (fun g => ⟨(1,g),rfl⟩)
  have hxy : X.char = Y.char := by
    rw [hchar]
    funext z
    change _ = Q.rep.char z.2
    rw [Q.char_rep]
    exact h z.1 z.2
  obtain ⟨e⟩ := (hx.iso_iff_char_eq hy).mpr hxy
  have hy1 : Y.ρ (t,1) = 1 := map_one Q.rep.ρ
  ext x
  apply e.toLinearEquiv.injective
  rw [Module.End.one_apply]
  change e _ = e x
  rw [e.comm, hy1, Module.End.one_apply]

theorem TimeTrivial.rep_one (h : P.TimeTrivial) (t : Multiplicative ℝ) :
    P.rep.ρ (t,1) = 1 :=
  h.rep_aux _ P.semisimple_rep P.char_rep t

theorem TimeTrivial.of_le (h : P.TimeTrivial) (h' : Q ≤ P) : Q.TimeTrivial := by
  obtain ⟨R,rfl⟩ := h'
  apply timeTrivial_of_rep
  intro t
  have hprod := h.rep_aux _ (Q.semisimple_rep.prod R.semisimple_rep) (by simp) t
  ext x
  exact congrArg Prod.fst (DFunLike.congr_fun hprod (x,0))


@[simp] theorem timeTrivial_add :
    (P+Q).TimeTrivial ↔ P.TimeTrivial ∧ Q.TimeTrivial :=
  ⟨fun h => ⟨h.of_le le_self_add, h.of_le le_add_self⟩, fun h => h.1.add h.2⟩

theorem TimeTrivial.comp_inr_le_iff (h : P.TimeTrivial) (h' : Q.TimeTrivial) :
    P.comp (inr ..) ≤ Q.comp (inr ..) ↔ P ≤ Q := by
  constructor
  · rintro ⟨R,hR⟩
    refine ⟨R.comp (snd ..), ?_⟩
    calc Q = _ := h'.comp_snd.symm
         _ = _ := by rw [hR,comp_add,h.comp_snd]
  · rintro ⟨R,rfl⟩
    rw [comp_add]; exact le_self_add

theorem TimeTrivial.det_one (h : P.TimeTrivial) (t : Multiplicative ℝ) :
    P.det (t,1) = 1 := by
  change LinearMap.det (P.rep.ρ _) = _
  rw [h.rep_one, map_one]

/-- Criterion on simple parameters. A uniform bound on the order of
determinants suffices, since the time line is divisible. -/
theorem Simple.timeTrivial_of_det (hs : P.Simple) {m : ℕ} (hm : 0 < m)
    (h : ∀ t, P.det (t,1) ^ m = 1) : P.TimeTrivial := by
  apply timeTrivial_of_rep
  intro t
  let d := P.dim * m
  let s := Multiplicative.ofAdd (t.toAdd / d)
  have hst : s ^ d = t := by
    have hd : 0 < (d : ℝ) := by exact_mod_cast Nat.mul_pos hs.dim_pos hm
    apply Multiplicative.toAdd.injective
    simp [s, nsmul_eq_mul, mul_div_cancel₀ _ hd.ne']


  have hc (g : TimeGroup G) : Commute (P.rep.ρ (s,1)) (P.rep.ρ g) :=
    (show Commute (s,(1:G)) g from Prod.ext (mul_comm ..)
      ((one_mul _).trans (mul_one _).symm)).map _
  obtain ⟨a,ha⟩ := FRep.Simple.exists_smul_of_commutes hs _ hc
  change P.rep.ρ (s,1) = a • 1 at ha
  have ha' : a ^ d = 1 := by
    specialize h s
    change LinearMap.det (P.rep.ρ _) ^ m = _ at h
    rw [ha, LinearMap.det_smul, map_one, mul_one, ← pow_mul] at h
    exact h
  have hz : (s,(1:G)) ^ d = (t,1) := Prod.ext hst (one_pow _)
  rw [← hz, map_pow, ha, smul_pow, ha', one_smul, one_pow]

theorem Simple.timeTrivial_iff (hs : P.Simple) :
    P.TimeTrivial ↔ ∀ t, P.det (t,1) = 1 :=
  ⟨TimeTrivial.det_one, fun h => hs.timeTrivial_of_det (m := 1) Nat.one_pos (by simpa)⟩

end OAI.NumberTheory.Langlands.Param
