/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
import OAI.NumberTheory.RankCircuits.Rich.Tactic
public import OAI.NumberTheory.RankCircuits.Dynamo.Toggle

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo.Zoom
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

@[local rich] private theorem global_readout {I : NSA.Obj} {x : I → ℝˢ} (hx : IsInternal x) :
    Global (fun i => readout (x i)) :=
  Global.res (r := fun i => smallClamp (x i)) (fun _ => by unfold smallClamp; trop) (by rich)

private theorem cap {F : ℝˢ → 𝕜} (l : Global F)
    (e0 : F 0 = 0) (e1 : F 1 = 0)
    (mid : ∀ x, 0 ≤ x → x ≤ 1 → ∀ y, 0 ≤ y → y ≤ 1 →
      2 * F ((x+y)/2) ≤ₐ[uR] F x + F y)
    {z} (lo : 0 ≤ z) (hi : z ≤ 1) :
    F z ≤ₐ[uR] 0 := by
  obtain ⟨x,h⟩ := Reward.exists_max (f:=fun x => F (min 1 (max x 0))) (by rich)
  let y := min 1 (max x 0)
  have b : 0 ≤ y ∧ y ≤ 1 := by unfold y; trop
  have m (t) (l : 0 ≤ t) (u : t ≤ 1) : F t ≤ F y := by
    simpa [max_eq_left l,min_eq_right u] using h t
  have k := m z lo hi
  by_cases e : 2*y ≤ 1
  · have a := mid 0 le_rfl (by trop) (2*y) (by trop) e
    rw [show (0+2*y)/2 = y from by trop] at a
    trop [m (2*y) (by trop) e]
  have a := mid 1 (by trop) le_rfl (2*y-1) (by trop) (by trop)
  rw [show (1+(2*y-1))/2 = y from by trop] at a
  trop [m (2*y-1) (by trop) (by trop)]


private theorem cap_interp {F : ℝˢ → 𝕜} (l : Global F)
    (mid : ∀ x, 0 ≤ x → x ≤ 1 → ∀ y, 0 ≤ y → y ≤ 1 →
      2 * F ((x+y)/2) ≤ₐ[uR] F x + F y)
    {z} (lo : 0 ≤ z) (hi : z ≤ 1) :
    F z ≤ₐ[uR] F 0 + ρ z * (F 1 - F 0) := by
  have w := cap (F:=fun t => F t - (F 0 + readout t * (F 1 - F 0))) (by rich)
    (by xrtrop) (by xrtrop) (by
      intro x hx lx y hy ly
      have m : readout ((x+y)/2) = (readout x + readout y)/2 := by xrtrop
      rw [m]; xtrop [mid x hx lx y hy ly]) lo hi
  rw [readout_eq (by trop)] at w
  trop

variable (f : Ramp.Profile)

/-- Profile displacement² for a twofold move. -/
def roll (s : ℝˢ) := 2 * readout (f.sq s)

@[legal] theorem legal_roll : Legal (roll f) := by unfold roll; legal

theorem roll_neg (s) : roll f (-s) = roll f s := by simp [roll,f.even]

private def peak := 2 * ρ f.speed2

private def lag (s : ℝˢ) := peak f * readout s ^ 2 - roll f s


private theorem lag_eq {s} (b : |s| ≤ 1) :
    lag f s = 2 * ρ (f.speed2 * s^2 - f.sq s) := by
  unfold lag peak roll
  have ms : |f.sq s| ≤ smallCap := by trop [f.le_sq s,f.nonneg s]
  rw [readout_eq (by trop),readout_eq ms,
    Scale.res_sub (by trop) (by trop),Scale.res_mul (by trop) (by trop),Scale.res_pow (by trop)]
  ring

private theorem lag_nn {s} (b : |s| ≤ 1) : 0 ≤ lag f s := by
  rw [lag_eq f b]; rtrop [f.upper s,f.nonneg s]

private theorem lag_le {s} (b : |s| ≤ 2*tick) :
    lag f s ≺ τ^2 / uR^40 := by
  rw [lag_eq f (by trop)]
  unfold τ uR
  xrtrop [f.lower s,f.upper s]

variable {A : Arena topS} {V : A.Obj} (X : ℝˢ → V.Pt)
variable (path : ∀ x, |x| ≤ 1 → ∀ y, |y| ≤ 1 →
  (X x).d (X y)^2 =ₐ[uR] roll f (y-x))
include X path

private theorem parallelogram {x y} (bx : |x| ≤ 1) (by' : |y| ≤ 1) :
    roll f x + roll f y ≤ₐ[uR] 2*roll f ((x+y)/2) + 2*roll f ((x-y)/2) := by
  let m := (x+y)/2
  let t := (x-y)/2
  have bm : |m| ≤ 1 := by unfold m; trop
  have bt : |t| ≤ 1 := by unfold t; trop


  have from_zero {s} (b : |s| ≤ 1) : (X 0).d (X s)^2 =ₐ[uR] roll f s := by
    simpa using path 0 (by trop) s b
  have h := (X 0).d_quad (X t) (X m) (X x)
  have u := path t bt m bm
  have v := path t bt x bx
  have w := path m bm x bx
  have eq : m-t=y ∧ x-t=m ∧ x-m=t := by unfold m t; trop
  rw [eq.1] at u
  rw [eq.2.1] at v
  rw [eq.2.2] at w
  have g : 2*(X 0).d (X t)*(X m).d (X x) ≤
      (X 0).d (X t)^2 + (X m).d (X x)^2 := by cash only [(X 0).d (X t) - (X m).d (X x)]
  change _ ≤ₐ[uR] 2*roll f m + 2*roll f t
  trop [from_zero bx,from_zero bt,from_zero bm]

private theorem lag_mid {x y} (bx : |x| ≤ 1) (by' : |y| ≤ 1) :
    2*lag f ((x+y)/2) ≤ₐ[uR] lag f x + lag f y := by
  have e := parallelogram f X path bx by'
  have n := lag_nn f (s:=(x-y)/2) (by trop)
  have i : 2*(peak f * readout ((x+y)/2)^2) + 2*(peak f * readout ((x-y)/2)^2) =
      peak f * readout x^2 + peak f * readout y^2 := by
    rw [show readout ((x+y)/2) = (readout x+readout y)/2 from by xrtrop,
      show readout ((x-y)/2) = (readout x-readout y)/2 from by xrtrop]
    ring
  unfold lag at n ⊢; trop

private theorem lag_gap {s} (b : |s| ≤ tick) :
    lag f s ≤ lag f ((1-thinFraction)*s) + zR*(τ^2 / uR^40) := by
  have h := cap_interp (F:=fun x => lag f ((1-thinFraction+x)*s)) (by unfold lag roll; rich)
    (fun x l u y p q => by
      rw [show (1-thinFraction+(x+y)/2)*s =
        ((1-thinFraction+x)*s+(1-thinFraction+y)*s)/2 by ring]
      exact lag_mid f X path (by xtrop) (by xtrop))
    (show 0 ≤ thinFraction from by trop) (by trop)
  rw [sub_add_cancel,one_mul,add_zero] at h
  change _ ≤ₐ[uR] _ + zR * _ at h
  xtrop [lag_nn f (s:=(1-thinFraction)*s) (by trop),
    lag_le f (s:=(1-thinFraction+1)*s) (by xtrop)]

/-- Chordal excess on a twofold rotation path. -/
theorem roll_fuse {s} (b : |s| ≤ tick) :
    (1-zR)*roll f (thinFraction*s) + zR*roll f ((1-thinFraction)*s) -
      zR*(1-zR)*roll f s ≤
      zR^2 * (τ^2 / uR^40) := by
  have u (x) : roll f x = peak f*readout x^2 - lag f x := by unfold lag; ring
  rw [u,u,u, show readout (thinFraction*s) = zR * readout s from by xrtrop unfold [zR],
    show readout ((1-thinFraction)*s) = (1-zR)*readout s from by
      rw [readout_eq (by trop),readout_eq (by trop),Scale.res_mul (by trop) (by trop)]
      rw [show ρ (1-thinFraction) = 1-zR from by xrtrop unfold [zR]] ]


  cash only [lag_nn f (s:=thinFraction*s) (by trop),lag_nn f (s:=s) (by trop),
    lag_gap f X path b,show 0 ≤ zR ∧ zR ≤ 1 by trop]
end OAI.NumberTheory.RankCircuits.Dynamo.Zoom
