/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Ceiling
public import OAI.NumberTheory.RankCircuits.Harp.Burst
public import OAI.NumberTheory.RankCircuits.Harp.Combine
public import OAI.NumberTheory.RankCircuits.Harp.Gentle
public import OAI.NumberTheory.RankCircuits.Harp.Peep
public import OAI.NumberTheory.RankCircuits.Spectral.Fee.Meet
public import OAI.NumberTheory.RankCircuits.XTrop.Residue

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive

open Square NSA Growth Igneous Tally Arena Dynamo Harp Harp.Pool
set_option synthInstance.maxSize 4096
variable (z : Archive) [z.Ukulele]

variable {I A B : NSA.Obj.{0}} {g : Scale}
  {P : Pool z.E I} {u : Query z.E I} {X Y : z.Z.Pt}
  {d : QPack z.E I B}

open ScaleSeq

/-- Common price unit. -/
@[trop_unfold] def BeatPrice (g : Scale) (w : ℝˢ) :=
  Zone g ∧ 0 < w ∧ g.Tiny w ∧ alto.Mod w⁻¹

@[trop_unfold] def length (u : Query z.E I) : topS.R := tuning (2 * u.rate)
@[trop_unfold] def width (w : ℝˢ) (u : Query z.E I) : topS.R := tuning (span w u)

omit [z.Ukulele] in
@[legal] lemma legal_width : Legal (z.width (I:=I)) := by unfold width; legal
omit [z.Ukulele] in
@[legal] lemma legal_length : Legal (z.length (I:=I)) := by unfold length; legal

/-- A point ready to play. -/
structure Stage (g : Scale) (X : z.Z.Pt) : Prop where
  gentle : z.Gentle X
  fits : X.Fits g

/-- All the queries of a pack are responsive at X. -/
def Playing (g : Scale) (P : Pool z.E I) (X : z.Z.Pt) (a : QPack z.E I A) : Prop :=
  ∀ i, Loss.Responsive g z.sounds (z.plunk P (a i)) X

/-- Input offer: clear, responsive queries with multiplicities. Uses proxy credit. -/
structure Credit (g : Scale) (P : Pool z.E I) (X : z.Z.Pt) (w : ℝˢ)
    (d : QPack z.E I B) (k : Counts B) (D : topS.R) : Prop where
  small : g.Small B
  clear (j) : P.Clear g (d j)
  play : z.Playing g P X d
  modest (j) : g.Mod (volumes w d k j)
  quote [topS.Small B] : z.yieldSum P X d (volumes w d k) =ₐ[g.v] D

/-- Output: clear queries of bounded total width. -/
structure Debit (g : Scale) (P : Pool z.E I) (w : ℝˢ)
    (a : QPack z.E I A) : Prop where
  small : alto.Small A
  clear (j) : P.Clear g (a j)
  total [topS.Small A] : g.Mod (Scale.sum (fun i => z.width w (a i))).val

variable {w : ℝˢ} {D : topS.R} {k : Counts B}

omit [z.Ukulele] in
theorem width_eq (cu : P.Clear g u) (p : BeatPrice g w) :
    z.width w u = z.length u / topS.res w := by xrtrop only [cu.fine,cu.literal,p]

theorem plunk_length (cu : P.Clear g u) (X) :
    z.length u * z.plunk P u X = z.noise (P.line u) X X := by
  rw [z.plunk_literal P cu.literal, z.ping_noise cu.vivid cu.fine.1.le
    (by trop only [cu.fine,cu.literal]),
    ← mul_assoc,show z.length u * topS.res (2 * u.rate)⁻¹ = 1 by
      xrtrop only [cu.fine,cu.literal],one_mul]

theorem plunk_width (cu : P.Clear g u) (p : BeatPrice g w) (X) :
    z.width w u * z.plunk P u X = z.noise (P.line u) X X / topS.res w := by
  rw [z.width_eq cu p,div_mul_eq_mul_div,z.plunk_length cu]

variable {z}

theorem Stage.up (s : z.Stage g X) (r : Loss.Rise g z.sounds X Y) :
    z.Stage g Y :=
  ⟨s.gentle.adjoin r.toExpand, r.fits s.fits⟩

namespace Credit

variable (c : z.Credit g P X w d k D) (p : BeatPrice g w)
include c p

theorem count (j) : alto.Mod (k j) := by
  have m := c.modest j; rw [volumes_apply] at m
  trop only [p,m,(c.clear j).fine,(c.clear j).literal]

theorem amount (j) :
    tuning (volumes w d k j) = topS.res (k j) * z.width w (d j) := by
  rw [volumes_apply]
  xrtrop only [p,c.count p j,(c.clear j).fine]

omit p in
theorem mod_yield [topS.Small B] :
    g.Mod (z.yieldSum P X d (volumes w d k)).val := by
  have := c.small
  unfold yieldSum; vfocus_sum
  intro j; rtrop only [c.modest j,(c.play j).mod]

theorem mod : g.Mod D.val := by
  have : topS.Small B := c.small.mono (by trop)
  rtrop only [p,c.quote,c.mod_yield]

theorem up (s : z.Stage g X) (r : Loss.Rise g z.sounds X Y) :
    z.Credit g P Y w d k D where
  small := c.small
  clear := c.clear
  play j := (c.play j).up s.fits r
  modest := c.modest
  quote := by
    have := c.small
    intro; apply AlmostEq.trans _ c.quote
    unfold yieldSum; vfocus_sum
    intro j; xrtrop only [p,c.modest j,(c.play j).rise r]

end Credit

end OAI.NumberTheory.RankCircuits.Archive
