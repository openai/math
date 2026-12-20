/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Quote
public import OAI.NumberTheory.RankCircuits.Harp.Portrait

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive

open Square NSA Growth Igneous Tally Arena Dynamo Harp Harp.Pool Harp.Arc ScaleSeq
set_option synthInstance.maxSize 4096
variable (z : Archive) [z.Ukulele]
variable {I B : NSA.Obj.{0}} {g : Scale}
  {P : Pool z.E I} {X : z.Z.Pt}
  {d : QPack z.E I B}
variable {w : ℝˢ} {D : topS.R} {k : Counts B}

variable {z}

namespace Credit

variable (c : z.Credit g P X w d k D) (p : BeatPrice g w)
include c p

theorem reps [topS.Small B] [topS.Small (Reps k)]
    (f : Query z.E I → topS.R) (lf : Legal f := by legal) :
    Scale.sum (fun t => z.width w (repeatBy k d t) * f (repeatBy k d t)) =
      Scale.sum (fun i => tuning (volumes w d k i) * f (d i)) := by
  have q (i) : topS.Mod (k i) := by trop only [c.count p i]
  simp only [repeatBy_apply]
  refine (sum_reps q (f := fun i => z.width w (d i) * f (d i)) (by legal)).trans ?_
  congr 1
  funext i
  rw [← mul_assoc,c.amount p]

theorem debit : z.Debit g P w (repeatBy k d) := by
  have := c.small
  have : alto.Small B := c.small.mono (by trop)
  have : topS.Small B := c.small.mono (by trop)
  refine ⟨small_reps (c.count p),fun i => by rw [repeatBy_apply]; exact c.clear _,?_⟩
  intro _
  have q := c.reps p (fun _ => 1)
  simp only [mul_one] at q
  rw [q]
  vfocus_sum; intro i; rtrop only [p,c.modest i]

theorem lower {D'} (b : z.Bid g P X w (repeatBy k d) D') :
    D ≤ₐ[g.v] D' := by
  have : topS.Small B := c.small.mono (by trop)
  have : topS.Small (Reps k) := b.small.mono (by trop)
  have h := b.lower (fun i => by rw [repeatBy_apply]; exact c.play _)
  rw [c.reps p (fun u => z.plunk P u X)] at h
  change z.yieldSum P X d (volumes w d k) ≤ₐ[g.v] D' at h
  rtrop only [c.quote,h]

end Credit

theorem Playing.credit [topS.Small B] (r : z.Playing g P X d)
    {e} (h : P.Bright g d e)
    (le : g ≤ topS)
    (same : ∀ i, volumes w d k i =ₐ[g.v] e i) :
    z.Credit g P X w d k (z.yieldSum P X d e) where
  small := h.small
  clear := h.clear
  play := r
  modest i := by trop only [same i,h.mod i]
  quote := by
    intro _
    have := h.small
    unfold yieldSum
    vfocus_sum
    intro i
    xrtrop only [le,same i,h.mod i,(r i).mod]

end OAI.NumberTheory.RankCircuits.Archive
