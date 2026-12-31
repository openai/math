module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Pattern
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.KernelBasic
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.StampOps
public import OAI.NumberTheory.Langlands.FundamentalCurve.GammaAPI

/-!
# Stamping and generic sections
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac
open ArithmeticIntersections FundamentalCurve

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {A : T.Atlas}
  [A.Valid] (r : Reed A) {X : B.R.N}

abbrev sec (w : NNReal) (d : (duo T).pred X) :
    (duo T).pred (A.tapeWire w ⊗ₒ X) := A.Γ r.y w.prop d

variable [HaveDiagLength] [B.Valid] [T.Valid] [SecondCountableTopology T.K]
  {p : Profile T.K} {w : NNReal}

theorem sec_le_image (h : p.mass ≤ w) (d : (duo T).pred X) :
    r.sec w d ≤ r.image w p d :=
  (duo T).map_mono _ (r.laws.sections_le h d)

theorem generated (h : p.mass ≤ w) {d : (duo T).pred X} {k : ℝ}
    (hd : T.SlopeLower r.y d k) (hk : p.mass ≤ w + k) :
    r.image w p d = r.sec w d ⊔ r.den w p X := by
  rw [image, r.laws.generated h hd hk, (duo T).map_sup, r.braid_den]
  rfl

omit [HaveDiagLength] in
theorem den_bot [LevelSourceAPI] (h : (w : ℝ) ≤ p.mass) (X) :
    r.den w p X = ⊥ := by
  refine (eq_of_le_of_rk_ge bot_le ?_).symm
  rw [den, WireSys.rk_cyl, A.rk_kernel, max_eq_right, mul_zero, zero_mul]
  · simp
  · exact sub_nonpos.mpr h

variable [r.Stamped] [r.M.R.IsDense]

theorem stamp_slot_broad (h : p.mass ≤ w) (X) :
    r.stamp w (r.slot p X) = r.den w p X := by
  rw [← r.red_bot, r.stamped.red h, r.image_bot h]

theorem stamp_slot [LevelSourceAPI] (w : NNReal) (p : Profile T.K) (X) :
    r.stamp w (r.slot p X) = r.den w p X := by
  rcases le_or_gt p.mass (w : ℝ) with h|h
  · exact r.stamp_slot_broad h X
  have hp := w.coe_nonneg.trans_lt h
  let c : NNReal := ⟨w / p.mass, div_nonneg w.coe_nonneg hp.le⟩
  have le : c • p ≤ p := by
    intro x
    rw [Profile.smul_apply]
    exact mul_le_of_le_one_left (p.nonneg x) ((div_le_one hp).mpr h.le)
  have e : (c • p).mass = w := by
    rw [Profile.mass_smul]
    exact div_mul_cancel₀ _ hp.ne'
  have g := r.stamp_mono w (r.woven_slot p X) (r.woven_slot (c • p) X)
    (r.L.slot_anti _ le)
  rw [r.stamp_slot_broad e.le, r.den_bot e.ge] at g
  rw [r.den_bot h.le]
  exact bot_unique g

theorem stamp_generated (h : p.mass ≤ w) {d : (duo T).pred X} {k : ℝ}
    (hd : T.SlopeLower r.y d k) (hk : p.mass ≤ w + k) :
    r.stamp w (r.red p d) = r.sec w d ⊔ r.stamp w (r.slot p X) := by
  rw [r.stamped.red h, r.generated h hd hk, stamp_slot_broad _ h]

theorem stamp_top (w : NNReal) (X) : r.stamp w (⊤ : r.Pan X) = ⊤ := by
  have h : (0 : Profile T.K).mass ≤ w := by simp
  rw [← r.red_top 0, r.stamped.red h, r.image_top h]

theorem rad_den_all [LevelSourceAPI] {v : NNReal} (h : w ≤ v) (i)
    (p : Profile T.K) (X) :
    (duo T).pre (A.rad i w.prop v.prop ▷ₐ X) (r.den v p X) = r.den w p X := by
  rw [← stamp_slot, ← stamp_slot, r.stamped.rad h i (r.woven_slot p X)]

omit [r.M.R.IsDense] in
theorem sec_red [GammaAPI] (w : NNReal) (p : Profile T.K) (d : (duo T).pred X) :
    r.sec w d ≤ r.stamp w (r.red p d) := by
  let v := max w (⟨p.mass,p.mass_nonneg⟩ : NNReal)
  have hv : p.mass ≤ v := NNReal.coe_le_coe.mpr (le_max_right w ⟨p.mass,p.mass_nonneg⟩)
  have h : w ≤ v := le_max_left ..
  let i := Classical.arbitrary Nat.Primes
  rw [sec, ← (A.gammaLaws r.y w.prop).rad h i, ← r.stamped.rad h i (r.woven_red p d),
    r.stamped.red hv]
  exact (duo T).pre_mono _ (r.sec_le_image hv d)

variable [r.M.R.FormComplete] {x : r.Pan X}

theorem sec_widen [GammaAPI] (w : NNReal) (hx : r.Fits p x) (d : (duo T).pred X) :
    r.sec w d ≤ r.stamp w (x.widen (r.M.cut d)) := by
  rw [hx.widen_eq]
  exact (r.sec_red w p d).trans (r.stamp_mono w (r.woven_red p d)
    ((r.woven_red p d).sup hx.woven) le_sup_left)

theorem gap_sec [GammaAPI] (w : NNReal) (hx : r.Fits p x) (d : (duo T).pred X) :
    gap (r.sec w d) (r.stamp w x) ≤ x.cost (r.M.cut d) := by
  rw [hx.bound.cost_eq le_rfl]
  exact (gap_mono_left (r.sec_widen w hx d) _).trans
    (r.stamped.gap_le w (hx.widen d).woven hx.woven)

theorem gap_sec_eq (h : p.mass ≤ w) (hx : r.Fits p x) {d : (duo T).pred X} {k : ℝ}
    (hd : T.SlopeLower r.y d k) (hk : p.mass ≤ w + k) :
    gap (r.sec w d) (r.stamp w x) = x.cost (r.M.cut d) := by
  rw [r.cost_image h hx, r.generated h hd hk, ← r.stamp_slot_broad h]
  have he := r.stamp_mono w (r.woven_slot p X) hx.woven hx.le
  rw [gap_eq, gap_eq, sup_assoc, sup_eq_right.mpr he]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
