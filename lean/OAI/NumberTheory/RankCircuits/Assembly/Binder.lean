/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Bookend
public import OAI.NumberTheory.RankCircuits.SQ.Eng.Board

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth HX HX.Obj Square Igneous Freeze VF

variable [PlaceAPI] {z : Archive}

set_option synthInstance.maxSize 4096


open Param St ScaleSeq Filter

namespace Cab

local notation "V" => z.main.X boot
local notation "ν" => z.main.G.res boot.nu
local notation "body" => z.torque.body boot 0
local notation "m" => deskScale

variable {F : Cab z}

open Collision Pas
local notation "μ" => HDist.unif z.Spect
local notation "ave" => rexpect μ

variable {k : Steps z} {p : Param}

variable {ε : ℝˢ} {w : ℝ}

local notation "e" => z.main.G.res ε
local notation "pnt" => z.main.G.ofReal w
local notation "rte" => z.main.G.ofReal (rate z p)

structure Postmarked (k : Steps z) (ε : ℝˢ) (w : ℝ) : Prop where
  eps : 0 < ε ∧ ε ≺ 1 ∧ deskScale.Mod ε⁻¹
  load : LoadsRaw k
  pos : 0 ≤ w
  phases (i) : phase 1 (k i)^2 ≤ std w * ε^2

section
omit [PlaceAPI]
variable (h : Postmarked k ε w)
include h

lemma Postmarked.pe : 0 < e ∧ e ≺ 1 ∧ 1 ≼ₐ[z.main.G.res gS.v] e := by
  rtrop only [h.eps]

lemma Postmarked.small (i) : |phase 1 (k i)| ≤ 1 := by
  trop only [h.eps,h.phases i]

lemma Postmarked.toll_le (i) : toll z k i ≤ pnt * e^2 := by
  unfold toll
  rw [←Scale.res_std, ←Scale.res_pow (by trop only [h.small i]),
      ←Scale.res_pow (by trop only [h.eps]),
      ←Scale.res_mul (by trop only) (by trop only [h.eps])]
  rtrop only [h.eps,h.phases i]

lemma Postmarked.ave_le :
    ave (toll z k) ≤ pnt * e^2 :=
  (ave_toll_bounds h.load h.toll_le).2

lemma Postmarked.bdd (p) : postage z p k ≼ 1 :=
  postage_bdd h.load (by trop only [h.pe]) h.toll_le

end

open SQ Eng

lemma rent_eq (A : (V).Flag) :
    rentBoot A = z.torque.hEnergy boot A := by
  unfold rentBoot Setup.hEnergy
  rw [div_eq_mul_inv]

lemma Ladder.recover [Passage] [PassagePlus] (l : Ladder F p ε)
    (h : Postmarked k ε w) :
    AnchorRecovery z.torque m ε boot (F.spine p k) (postage z p k).val := by
  let f := F.binderFolio h.load (lowGrid z) (by trop only) p
  have fl (A : (V).Flag) (a : A.On (lowGrid z).mesh) :
      -1 ≤ rentBoot A := by
    have t := CalSlot.boot'.floor (z:=z) (b:=couponCap) (by trop only)
      (by trop only) A ((lowGrid z).box a)
    rw [rentBoot,← div_eq_mul_inv]
    change -1 ≤ (voucher z boot ν couponCap).cost A
    trop only [t]
  have lane (i) : ∃ A : (V).Flag, A.On (lowGrid z).mesh ∧
      rentBoot A ≤ bill z p k i + e^10 ∧
      A.nd (F.binder p k (iconst _ i)) ≤ e^10 := by
    rw [F.binder_const]
    exact l.low _ (h.small i)
  obtain ⟨A,a,c,d⟩ := f.recover h.pe
    (by rw [bill_postage h.load]; exact h.bdd p) fl lane
  rw [bill_postage h.load, ←div_eq_mul_inv] at c
  change z.torque.hEnergy boot A ≤ _ at c
  rw [F.binder_id] at d
  rw [←Scale.res_pow (by trop only [h.eps])] at c d
  refine ⟨A,((lowGrid z).box a).mono (by trop only), ?_,?_⟩ <;>
    rtrop only [h.eps,c,d]

lemma Ladder.floor (l : Ladder F p ε) (h : Postmarked k ε w) :
    ∃ C : ℝˢ, 0 ≤ C ∧ C ≼ 1 ∧ ∀ A : (V).Flag, A.box testCap →
      (postage z p k).val ≤ₐ[deskScale.v] (z.torque.hEnergy boot A).val +
        C * ε ^ 2 * (A.nd (F.spine p k)).val + ε ^ 3 := by
  let f := F.binderFolio h.load (topGrid z) (by trop only) p
  let C := rte * pnt * incline z
  have rp : 0 < rte := boot_floor_rate_nn _
  have ip := incline_pos (z:=z)
  have cp : 0 ≤ C ∧ C ≼ 1 := by
    constructor
    · unfold C; exact mul_nonneg (mul_nonneg rp.le ((cast_le ..).mpr h.pos)) ip.le
    · unfold C incline; trop only
  refine ⟨C.val, by rtrop only [cp], by rtrop only [cp], ?_⟩
  have lane (i) (Z : (V).Flag) (b : Z.On (topGrid z).mesh) :
      bill z p k i ≤ rentBoot Z + C * e^2 * Z.nd (F.binder p k (iconst _ i)) + e^10 := by
    rw [F.binder_const]
    apply (l.top _ (h.small i) _ b).trans
    have a : meter z p (k i) * incline z ≤ C * e^2 := by
      change rte * toll z k i * incline z ≤ _
      unfold C
      linear_combination rte*(incline z)*(h.toll_le i)
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right a (Z.nd_nonneg _))) le_rfl
  intro A b
  obtain ⟨Z,g,n,d⟩ := (topGrid z).snap (body) b
  have t := f.lower h.pe (c:=C*e^2) (by trop only [cp,h.pe]) lane g
  rw [bill_postage h.load,F.binder_id] at t
  have d' := mul_le_mul_of_nonneg_right (neg_le_neg d)
    (show 0 ≤ (ν)⁻¹ by rtrop only [boot_good])
  have u := nudged_nd n (by trop only) (by trop only)
  have kcost : postage z p k ≤ₐ[z.main.G.res deskScale.v] z.torque.hEnergy boot A +
      C * e ^ 2 * A.nd (F.spine p k) + e ^ 3 := by
    rw [←rent_eq,rentBoot]
    have xu : Z.nd A ≺ₐ[z.main.G.res deskScale.v] 1 := by rtrop only [u,Z.nd_nonneg A]
    have eq : Z.nd (F.spine p k) =ₐ[z.main.G.res deskScale.v] A.nd (F.spine p k) :=
      by trop only [xu,Z.abs_nd_sub A (F.spine p k)]
    trop only [eq.mul_left (by rtrop only [cp,h.pe] : C * e^2 ≼ₐ[z.main.G.res deskScale.v] 1),
      t,d',h.pe]
  rw [←Scale.res_pow (by trop only [h.eps]),←Scale.res_pow (by trop only [h.eps])] at kcost
  rw [←Scale.res_val C, ←Scale.res_mul C.mod (by trop only [h.eps]),
    ←Scale.res_val (A.nd _),
    ←Scale.res_mul (Scale.Mod.mul C.mod (by trop only [h.eps])) (A.nd _).mod] at kcost
  rtrop only [h.eps,kcost]
