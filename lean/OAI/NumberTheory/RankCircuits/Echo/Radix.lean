/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Slice
public import OAI.NumberTheory.RankCircuits.Echo.Screen

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096


namespace Station
open Params Chassis Sheets Plates Trial Factory

/-- Setting for a section broken into two digits. -/
@[trop_unfold] def Radix (z : Station) (p : HPrime) (w y x : ℝˢ) :=
  z.Has p ∧ z.Width w ∧ z.Width y ∧ x = w+y

variable {z : Station} {p : HPrime} {w y x : ℝˢ}

def shiftCode (z : Station) (p : HPrime) (w : ℝˢ) := z.powMat p (z.step p w)
@[legal] theorem legal_shiftCode : Legal z.shiftCode := by unfold shiftCode; legal

namespace Radix

variable (r : z.Radix p w y x)
include r

theorem has : z.Has p := r.1
theorem head : z.Width w := r.2.1
theorem tail : z.Width y := r.2.2.1
theorem sum : x = w+y := r.2.2.2
theorem width : z.Width x := by trop

theorem headPass : z.Pass w x 1 := r.head.pass r.width (by trop)
theorem tailPass : z.Pass y x (z.shiftCode p w) :=
  ⟨r.tail,r.width,z.ok_powMat _ _,by unfold shiftCode; trop⟩


omit r in
theorem fullPow (z : Station) (p : HPrime) (e : ℤˢ) : z.Full (z.powMat p e) := by
  apply z.full_scalar
  standardize
  exact zpow_ne_zero _ (Nat.cast_ne_zero.mpr p.prop.ne_zero)


theorem copair : ((z.vx w x 1).copair (z.vx y x (z.shiftCode p w))).Bijective := by
  rw [shiftCode,z.powMat_ofNat]
  apply z.vx_radix r.head r.tail r.width _ (by trop)
  · rw [z.logSize_power]
    exact z.step_sharp r.has r.head.1
  · generalize z.step p w = e
    standardize
    exact pow_pos p.prop.pos _

theorem tail_injective : (z.vx y x (z.shiftCode p w)).Injective := by
  intro s u v eq
  have := r.copair.1 (x := HX.Obj.El.pair 0 u) (x' := HX.Obj.El.pair 0 v) (by simp [eq])
  simpa using congrArg HX.Obj.El.snd this

theorem tail_injective_hot (h) :
    ((z.vy p y x (z.shiftCode p w)).bar h).Injective :=
  (z.vy_inj r.has r.tailPass r.tail_injective).quo_prefix h
    (z.free_Vy r.has r.tail) (z.free_Vy r.has r.width)

theorem cut_head : (z.cut p x w).comp (z.vy p w x 1) = Hom.id _ :=
  z.cut_vy r.has r.head r.width (by trop)

theorem cut_tail : (z.cut p x w).comp (z.vy p y x (z.shiftCode p w)) = 0 :=
  z.cut_shift_zero r.has r.tail r.width (by trop) r.head (by trop)


variable {h : z.G.R}

theorem cut_leak (hn : 0 ≤ h) (hb : h ≤ z.B) (U T) :
    ((z.sec w).barRed p h U).leak (((z.cut p x w).bar h).image ((z.sec x).barRed p h T))
      ≤ h * ((z.vx w x 1).image U).leak T := by
  have a := ((z.sec_arrow r.headPass).spec r.has).barRed_leak hn hb U T
  apply le_trans _ a
  have e := ((z.cut p x w).bar h).leak_image_le
    (((z.vy p w x 1).bar h).image ((z.sec w).barRed p h U)) ((z.sec x).barRed p h T)
  rwa [←Hom.image_comp, ←Hom.bar_comp, r.cut_head, Hom.bar_id, Aperture.Screen.image_id] at e

theorem cut_dim (hn : 0 ≤ h) (hb : h ≤ z.B) (T V) :
    (((z.cut p x w).bar h).image ((z.sec x).barRed p h T)).dim
      ≤ h * (T.dim - V.dim + ((z.vx y x (z.shiftCode p w)).image V).leak T) := by
  let R := ((z.vy p y x (z.shiftCode p w)).bar h).image ((z.sec y).barRed p h V)
  have sub : R ≤ ((z.cut p x w).bar h).ker := by
    unfold R
    rw [←Hom.preimage_bot, ←Hom.image_le, ←Hom.image_comp,
      ←Hom.bar_comp, r.cut_tail, Hom.bar_zero]
    rw [Hom.image_le]
    intro i u hu
    simp
  rw [←Obj.Sub.leak_bot, Hom.leak_image, Hom.preimage_bot]

  apply (Obj.Sub.leak_anti_right _ sub).trans
  have a := ((z.sec_arrow r.tailPass).spec r.has).barRed_leak hn hb V T
  have rd : R.dim = h * V.dim :=
    ((r.tail_injective_hot h).dim_image _).trans ((z.sec y).barRed_free r.has hn hb V).dim
  rw [Obj.Sub.leak_eq,rd,sup_comm]
  change R.leak _ ≤ _ at a
  rw [Obj.Sub.leak_eq, ((z.sec x).barRed_free r.has hn hb T).dim] at a
  rw [mul_add,mul_sub]
  cash only [a]

end Radix
end Station
end OAI.NumberTheory.RankCircuits.Square
