/- Changed for OAI.NumberTheory.EllipticRank. -/
module
public import OAI.NumberTheory.RankCircuits.Crystal.Parcel
public import OAI.NumberTheory.RankCircuits.Harp.Mouthpiece

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Archive
open NSA

open Growth ScaleSeq Square Igneous HX
set_option synthInstance.maxSize 4096

variable (z : Archive)

open Arena
variable [z.Ukulele]

open Harp Dynamo Crystal.Port
variable {X : z.Z.Pt} {C : NSA.Obj.{0}} {c : ToneSpace z.E ⟶ᵢ C} {m n : Rod z.E}

variable {z}

lemma fare_noise {a b : Line z.E} (ha : Vivid a) (hb : Vivid b) (X : z.Z.Pt) (t : topS.R) :
    (z.driveActor (play a) X).owe (z.driveActor (play b) X) (-t) =
      z.noise (a / b) X (X.shift t) := by
  have e : b * (a / b) = a := by
    have := hb.ring
    standardize with this
    ext i
    exact mul_div_cancel₀ _ (this i)
  rw [z.noise_sound (ha.div hb), Pt.owe_shift_right, zero_sub,
    ← (z.sound b).owe (z.sound _ X), ← Arena.Obj.Iso.mul_apply, ← z.sound_mul hb (ha.div hb), e]
  rfl

variable [z.RichHarp]

private theorem bump {q d : ℝˢ} (mq : gS.Tiny q)
    (nd : 0 ≤ d) (m : gS.Mod (d*q)) :
    gS.Mod (((hnceil d + 2 : ℕˢ) : ℝˢ) * q) ∧
    ((hnceil d + 2 : ℕˢ) : ℝˢ) * q =ₐ[gS.v] d*q := by
  have s : ((hnceil d + 2 : ℕˢ) : ℝˢ) - d ≼ 1 := by xrtrop +cash
  have a : ((hnceil d + 2 : ℕˢ) : ℝˢ) * q =ₐ[gS.v] d*q := by
    unfold AlmostEq
    rw [← sub_mul]
    trop
  trop

/-- Sharp coupon, paid-per-prime formulation. -/
theorem coupon_prime {p : HPrime} {v : Roving z.E} {d e q r : ℝˢ} {j : ℕˢ}
    (fits : X.Fits gS) (mild : z.Mellow c X)
    (hm : z.Guarded X m q) (hn : z.Guarded X n r)
    (hp : TestPrime z.E p) (hj : j ≤ tiltBudget * Q 1300)
    (pd : 0 ≤ d) (bd : d ≤ roof z.E) (pe : 0 ≤ e) (be : e ≤ roof z.E)
    (md : gS.Mod (d*q)) (me : gS.Mod (e*r))
    (ready : Crystal.Port.Ready c m n p j d e v) :
    ∃ A B, Seal p v A B ∧
      ((z.driveActor A X).owe (z.driveActor B X) (-topS.res (j / tiltBudget))).val ≤ₐ[gS.v]
        d*q*z.toot X m q + 8*(e*r*z.toot X n r) := by
  obtain ⟨a,b,ha,hb,sel,vouch⟩ := ready.parcel hp hj bd be
  replace ha : Vivid a := ⟨ha.1,ha.2⟩
  replace hb : Vivid b := ⟨hb.1,hb.2⟩
  refine ⟨_,_,sel,?_⟩
  rw [fare_noise ha hb]
  obtain ⟨mD,aD⟩ := bump (by trop [hm.fine]) pd md
  obtain ⟨mE,aE⟩ := bump (by trop [hn.fine]) pe me
  have w := z.sharp_erosion mild fits hm.paid hn.paid (.inr ⟨hm.leash,hn.leash⟩)
    vouch (ha.div hb) mD mE (by push_cast; trop) (by push_cast; trop)
  rw [show ((j + 16*sealDepth : ℕˢ) : ℝˢ) - ((16*sealDepth : ℕˢ) : ℝˢ) = j by
    standardize; simp] at w
  xtrop only [w,aD,aE,hm.price,hn.price]

end OAI.NumberTheory.RankCircuits.Archive
