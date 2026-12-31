module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Meridian.Character
public import OAI.NumberTheory.Langlands.MoveArch
public import OAI.NumberTheory.Langlands.FullLocalPicard.Picard
public import OAI.NumberTheory.Langlands.FieldMask
import OAI.NumberTheory.Langlands.LocalArcExists

/-!
# Gaussian coordinate on motion

The motion lift is compatible on all finite stabilizers via Picard.
Its square on the compact gives a convenient complex phase character.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Meridian

open _root_.NumberField LocalWeil GlobalLanglandsGroup
open scoped ComplexConjugate

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K] [FullLocal K]
  {F : Type} [Field F] [NumberField F]

/-- A coordinate working in a given rational orientation `X`. -/
structure Dial (e : ClosureHom ℚ F) (P : Pin F)
    {w : InfinitePlace ℚ} (X : Prolong K (.id ℚ) w) where
  v : InfinitePlace F
  δ : ℂ →+* ℂ
  z : ZF K e →ₜ* ℂˣ
  time (t) : (z (t,1) : ℂ) = Real.exp (t.toAdd / 2)
  fin {v' : FinPlace F} (Y : Prolong K e v') (x) :
    (z (Y.locFin x) : ℂ) = δ (P.coord v (IdeleClass.single v'.toPlace
      (classGeom _ (Y.proj x.1))))
  axis (x : ℂˣ) :
    ∃ y, ZF.subtype K e y = ZF.subtype K _ (X.locInf (ofComplex _ x)) ∧ z y = x

namespace Dial

open Langlands

variable {e : ClosureHom ℚ F} {P : Pin F}
  {w : InfinitePlace ℚ} {X : Prolong K (.id ℚ) w}


theorem build [FullLocalMoveArch K] [HasPicard K] [Picard K] [FullLocalPicard K]
    (D : District F) (e : ClosureHom ℚ F) (P : Pin F)
    (X : Prolong K (.id ℚ) w) : Nonempty (Dial e P X) := by
  obtain ⟨v,Y,a,ha,_⟩ := LocalArc.exists_above_inf X
    (MotionArc.incl K e (show e.comp _ = e from rfl))
  let r : ℂˣ →ₜ* ℂˣ := ⟨a.g.archTwistUnits,a.g.continuous_archTwistUnits a.continuous⟩
  have rr (x) : ((r.comp ((P.coord v).comp (picardGeom K e))) x).val =
      a.g.archTwist ((P.coord v (picardGeom K e x)).val) := a.g.coe_archTwistUnits _
  refine ⟨⟨v,a.g.archTwist,r.comp ((P.coord v).comp (picardGeom K e)), ?_, ?_, ?_⟩⟩
  · intro t
    rw [rr]
    rw [picardGeom_apply, Picard.split, ← map_inv,P.coord_split v D]
    rcases a.g.archTwist_or a.continuous with h|h <;> simp [h, -Complex.ofReal_exp]
  · intro v' U x
    rw [rr]
    rw [picardGeom_apply, FullLocalPicard.picard_fin, ← map_inv, ← classGeom_apply]
  · intro x
    refine ⟨Y.locInf (ofComplex _ (a.g.archTwistUnits x)), ?_, Units.ext ?_⟩
    · have hy := FullLocalMoveArch.transport_arch a (a.g.archTwistUnits x)
      rw [map_ofComplex,a.g.archTwistUnits_involutive a.continuous x] at hy
      rw [← hy,MotionArc.subtype_map]
      have : (1,a.a.k) = (1 : TimeGroup K) := by rw [ha]; rfl
      rw [this, one_mul, inv_one,mul_one]
    · have := D.quad.2
      have hv := InfinitePlace.not_isReal_iff_isComplex.mpr (IsTotallyComplex.isComplex v)
      rw [rr]
      rw [picardGeom_apply, FullLocalPicard.picard_inf, ← map_inv, ← classGeom_apply, P.coord_arch v hv,
        a.g.coe_archTwistUnits]
      exact a.g.archTwist_involutive a.continuous _

variable (d : Dial e P X)

lemma mul_conj (y : ZF K e) :
    (d.z y : ℂ) * conj (d.z y : ℂ) = Real.exp y.1.toAdd := by
  let f : KF K e →ₜ* ℂˣ := d.z.comp (ContinuousMonoidHom.inr _ _)
  obtain ⟨u,-,h⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (Units.continuous_val.comp f.continuous).norm.continuousOn
  have le (k) : ‖(f k : ℂ)‖ ≤ 1 := by
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr (f u).ne_zero)
    rw [mul_one, ← norm_mul, ← Units.val_mul, ← map_mul]
    exact h (Set.mem_univ _)
  have e (k) : ‖(f k : ℂ)‖ = 1 := le_antisymm (le k) (by
    calc
      1 = ‖(f k : ℂ)‖ * ‖(f k⁻¹ : ℂ)‖ := by
        rw [← norm_mul, ← Units.val_mul, ← map_mul,mul_inv_cancel,map_one,Units.val_one,norm_one]
      _ ≤ _ := mul_le_of_le_one_right (norm_nonneg _) (le _))
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  congr 1
  rcases y with ⟨t,k⟩
  change ‖(d.z (t,k) : ℂ)‖ ^ 2 = Real.exp t.toAdd
  rw [show (t,k) = (t,1)*(1,k) by simp, map_mul, Units.val_mul, d.time, norm_mul]
  rw [show ‖(d.z (1,k) : ℂ)‖ = 1 from e _, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    sq, ← Real.exp_add, add_halves]

def twist : ℂˣ →ₜ* ℂ where
  toFun z := z.val / conj z.val
  map_one' := by simp
  map_mul' x y := by simp [mul_div_mul_comm]
  continuous_toFun :=
    Units.continuous_val.div (Complex.continuous_conj.comp Units.continuous_val)
      (fun x => by simp)

/-- Phase. -/
def phase : galMask K (fieldMask e) →ₜ* ℂ :=
  twist.comp (d.z.comp ((ContinuousMonoidHom.inr _ _).comp
    ((fieldMask.toKF K e) : _ →ₜ* _)))

lemma phase_norm (k) : ‖d.phase k‖ = 1 := by
  change ‖twist (d.z (1, fieldMask.toKF K e k))‖ = 1
  generalize d.z _ = x
  change ‖x.val / conj x.val‖ = 1
  simp

lemma phase_ratio (y : ZF K e) (k : galMask K (fieldMask e)) (hk : k.val = y.2.val) :
    d.phase k = (d.z y : ℂ) / conj (d.z y : ℂ) := by
  change twist (d.z (1, fieldMask.toKF K e k)) = twist (d.z y)
  rcases y with ⟨t,u⟩
  rw [show fieldMask.toKF K e k = u from Subtype.ext hk,
    show (t,u) = (t,1)*(1,u) by simp, map_mul,map_mul]
  have : twist (d.z (t,1)) = 1 := by
    change _ / conj _ = (1 : ℂ)
    rw [d.time, Complex.conj_ofReal, div_self (by simp)]
  rw [this, one_mul]

include d

lemma arch_mem (x : ℂˣ) :
    (X.locInf (ofComplex _ x)).2.val ∈ galMask K (fieldMask e) := by
  obtain ⟨y,h,-⟩ := d.axis x
  have : y.2.val = (X.locInf (ofComplex _ x)).2.val := congrArg Prod.snd h
  rw [← this]
  exact (mem_galMask_fieldMask ..).mpr y.2.property

lemma arch_phase (x : ℂˣ) :
    d.phase ⟨_,d.arch_mem x⟩ = (x : ℂ) / conj x.val := by
  obtain ⟨y,h,hy⟩ := d.axis x
  rw [d.phase_ratio y _ (congrArg Prod.snd h.symm),hy]

lemma j_not_mem : (X.locInf (j _)).2.val ∉ galMask K (fieldMask e) := by
  intro h
  let y : ZF K e :=
    ((X.locInf (j _)).1, ⟨_,(mem_galMask_fieldMask ..).mp h⟩)
  have hy : ZF.subtype K e y = ZF.subtype K _ (X.locInf (j _)) := rfl
  let x : ℂˣ := Units.mk0 _ Complex.I_ne_zero
  obtain ⟨a,ha,ea⟩ := d.axis x
  obtain ⟨b,hb,eb⟩ := d.axis (star x)
  have deg : absDegree w.Comp = 1 := by
    rw [w.absDegree_comp, InfinitePlace.mult, ite_eq_left (IsTotallyReal.isReal _)]
  have e1 : y * a = b * y := by
    apply ZF.subtype_injective K e
    rw [map_mul,map_mul,ha,hb,hy,← map_mul,← map_mul,← map_mul,← map_mul,
      j_mul_ofComplex deg]
  have e2 := congrArg d.z e1
  rw [map_mul,map_mul,ea,eb,mul_comm (d.z y)] at e2
  have ei : Complex.I = conj Complex.I := congrArg Units.val (mul_right_cancel e2)
  rw [Complex.conj_I] at ei
  have := congrArg Complex.im ei
  norm_num at this

lemma radial_pow (y : ZF K e) (k : galMask K (fieldMask e)) (hk : k.val = y.2.val)
    (n : ℕ) (m : ℤ) (hm : |m| ≤ n) :
    (d.z y : ℂ) ^ ((n : ℤ) + m).toNat * conj (d.z y : ℂ) ^ ((n : ℤ) - m).toNat =
      Real.exp (n * y.1.toAdd) * d.phase k ^ m := by
  rw [abs_le] at hm
  rw [← zpow_natCast, ← zpow_natCast (conj _), Int.toNat_of_nonneg (by omega),
    Int.toNat_of_nonneg (by omega), zpow_add₀ (Units.ne_zero _),
    zpow_sub₀ ((map_ne_zero _).mpr (Units.ne_zero _)), zpow_natCast,zpow_natCast,
    Real.exp_nat_mul,Complex.ofReal_pow,← d.mul_conj y,mul_pow,d.phase_ratio y k hk,
    div_zpow]
  ring

end Dial
end OAI.NumberTheory.Langlands.GaloisReciprocity.Meridian
