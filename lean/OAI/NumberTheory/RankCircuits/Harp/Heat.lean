/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.ArcUtter
public import OAI.NumberTheory.RankCircuits.XTrop.Residue
public import OAI.NumberTheory.RankCircuits.Harp.BurstBound

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Archive

open Square NSA Growth Igneous Arena Harp Harp.Pattern Harp.Arc ScaleSeq
set_option synthInstance.maxSize 4096
variable (z : Archive) [z.Ukulele]
variable {A I : NSA.Obj.{0}} {g : Scale}
  {X : z.Z.Pt}

/-- Forecast per variable, normalized by a common price tick r. -/
structure Heat (g : Scale) (X : z.Z.Pt) (x : Book z.E I)
    (r : topS.R) (d : I → topS.R) : Prop where
  scale : g ≤ alto
  gentle : z.Gentle X
  cheap : CheapBook x
  rate : 0 < r
  tiny : g.Tiny r.val
  legal_cost : Legal d
  nonneg : ∀ i, 0 ≤ d i
  heat {J : NSA.Obj.{0}} [g.Small J] [topS.Small J] [Nonempty J]
    (i : I) (p : J → z.Z.Pt) (lp : Legal p)
    (h : ∀ j, Loss.Rise g z.sounds X (p j)) :
    let Y := Pt.core p
    (z.noise (x i) Y Y / r : topS.R) ≤ₐ[g.v] d i

variable {z}

variable {x : Book z.E I} {c : Script z.E A I}
  {r : topS.R} {d : I → topS.R} {m : ℕˢ} {cap ε : topS.R}

lemma Heat.top (h : z.Heat g X x r d) : g ≤ topS :=
  h.scale.trans (by trop)

variable [topS.Small A] [Nonempty A]

private lemma Heat.rise (h : z.Heat g X x r d)
    {a : Book z.E A} (cheap : CheapBook a)
    (b : z.windfall X a ≤ cap * r) (cm : g.Mod cap.val) :
    Loss.Rise g z.sounds X (z.burst X a) where
  toExpand := z.expand_burst h.gentle cheap
  tiny := by
    change g.Tiny (z.windfall X a).val
    rtrop only [b,cm,z.windfall_nonneg X a,h.tiny,h.top]

private lemma Heat.fee (h : z.Heat g X x r d)
    {J : NSA.Obj.{0}} [g.Small J] [topS.Small J] [Nonempty J]
    (i : I) (p : J → z.Z.Pt) (lp : Legal p)
    (hp : ∀ j, Loss.Rise g z.sounds X (p j))
    (ep : 0 < ε) (em : g.Mod ε.val⁻¹) :
    z.noise (x i) (Pt.core p) (Pt.core p) ≤ (d i + ε) * r := by
  rw [← div_le_iff₀ h.rate]
  xrtrop only [h.heat i p lp hp,ep,em,h.top]

private lemma pay_step {a b r d M ε : topS.R} (rp : 0 < r) (m : 1 < M)
    (low : b ≤ (M - 1) * ε)
    (l : (M - 1) * (a - (d + ε) * r) ≤ M * (b * r)) :
    a / r ≤ b + (d + 2 * ε) := by
  rw [div_le_iff₀ rp]
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr m)).mp
  linarith only [l, mul_le_mul_of_nonneg_right low rp.le]

open IPred

/-- Cost of activating variable i. If all trials obey a normalized bound b
below cap, their bursts are rises of X, so we can forecast noise at
the trial meets. Apply the burst pencil and absorb its slightly
non-sharp factor (cap vs trial count). -/
lemma Heat.step (h : z.Heat g X x r d) (si : alto.Small I)
    (sc : ∀ j, SoftInk (c j))
    [g.Small (HFin m)] [topS.Small (HFin m)] [Nonempty (HFin m)]
    (mh : heightS.Mod m) (m1 : 1 < topS.res m)
    (ep : 0 < ε) (em : g.Mod ε.val⁻¹)
    (cm : g.Mod cap.val) (cb : cap ≤ (topS.res m - 1) * ε)
    {s : IPred I} {i : I} (hi : i ∉ s)
    {b} (bl : b < cap)
    (prev : ∀ p : Tab I m, z.windfall X (verses (mix x s p) c) / r ≤ b)
    (p : Tab I m) :
    z.windfall X (verses (mix x (plus i s) p) c) / r ≤ b + (d i + 2 * ε) := by
  have := si.finite
  let t := fun j => verses (mix x s (set p i j)) c
  have st := fun j => cheap_verses (cheap_mix h.cheap mh s (set p i j)) sc si
  have tr (j) : z.windfall X (t j) ≤ b * r := (div_le_iff₀ h.rate).mp (prev _)
  have rise (j) := h.rise (st j) ((tr j).trans (mul_le_mul_of_nonneg_right bl.le h.rate.le)) cm
  apply pay_step h.rate m1 (bl.le.trans cb)
  refine z.burst_bound h.gentle mh t (by legal) st (h.cheap i) (skim x c s p i)
    ?_ ?_ ?_ tr ?_
  · intro j; rw [skim_apply]; exact soft_delta si h.cheap (sc j) mh s p i
  · intro j k; unfold t; rw [verses_apply, verses_apply, skim_apply]; exact staged x _ p hi j
  · intro j k a; unfold t; rw [verses_apply, verses_apply, skim_apply]; exact staged_diff x _ p hi j k
  · intro k lk
    exact h.fee i _ (by legal) (fun j => rise (k j)) ep em

end OAI.NumberTheory.RankCircuits.Archive
