/- Changed for OAI.NumberTheory.EllipticRank. -/
module
public import OAI.NumberTheory.RankCircuits.Hearth.Mean
public import OAI.NumberTheory.RankCircuits.XTrop.Residue

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.Harp
open NSA

open Growth ScaleSeq Igneous Arena Hearth

set_option synthInstance.maxSize 4096

/-- Split-scale inequality: second does not exceed first. -/
@[trop_unfold] def Relief (x : topS.R) (y : gS.R) := y.val ≤ₐ[gS.v] x.val

namespace Relief
variable {x x' : topS.R} {y y' : gS.R}

lemma add (h : Relief x y) (k : Relief x' y') : Relief (x+x') (y+y') := by rtrop

lemma scale {c} (m : gS.Mod c) (h : Relief x y) :
    Relief (max (topS.res c) 0 * x) (max (gS.res c) 0 * y) := by
  xrtrop +cash

private lemma close {a b} (h : a =ₐ[topS.v] x.val) (k : b =ₐ[gS.v] y.val)
    (l : b ≤ₐ[gS.v] a) : Relief x y := by trop

lemma sum {I : NSA.Obj.{0}} [gS.Small I] [topS.Small I]
    {u : I → topS.R} {v : I → gS.R} (lu : Legal u) (lv : Legal v)
    (h : ∀ i, Relief (u i) (v i)) :
    Relief (Scale.sum u) (Scale.sum v) := by
  have := gS.small_hFinite I
  obtain ⟨f,hf⟩ := lu.approxRes
  obtain ⟨g,hg⟩ := lv.approxRes
  have le : hsum (fun i => g i) ≤ₐ[gS.v] hsum (fun i => f i) := by
    unfold hsum hsumOn
    apply heval_ale
    · exact gS.mod_mass _
    · legal
    · legal
    intro i _
    trop only [h i,hf i,hg i]
  have lo : hsum (fun i => f i) =ₐ[topS.v] (Scale.sum u).val :=
    Scale.sum_approx (f:=u) (g:=fun i => f i) (by legal) hf
  have hi : hsum (fun i => g i) =ₐ[gS.v] (Scale.sum v).val :=
    Scale.sum_approx (f:=v) (g:=fun i => g i) (by legal) hg
  exact close (a:=hsum fun i => f i) (b:=hsum fun i => g i) lo hi le

end Relief

namespace Instrument
variable {E : EC.Env}

section
variable {G : Scale} {A : Arena G} {V : A.Obj} (D : Instrument E V)
variable {b : ℝˢ} (a : Audible G b) (X : V.Pt) (f : Fuel)

open Stencil

def lyric (s : Stencil) : G.R :=
  f.total (fun r t => D.band a (stem E r t s) X)

@[legal] lemma legal_lyric : Legal (@lyric E G A V) := by
  unfold lyric Fuel.total; legal

def refrain : G.R :=
  D.band a (f.total (fun r _ => pen E r)) X

variable [G.Small Col]

lemma ballad :
    D.band a (f.fire E) X =
      max (G.res m⁻¹) 0 *
       (max (G.res hedge) 0 * Scale.sum (fun i => D.lyric a X f (axis i)) +
        Scale.sum (fun i => D.lyric a X f (extra i))) +
      D.refrain a X f := by
  cases f using Fuel.cases <;>
    simp only [Fuel.fire,refrain,lyric,Fuel.total_one,Fuel.total_pair,ign,j,bank,
      band_add,Loss.add_apply,band_scale,Loss.smul_apply,band_sum_apply]
  rename_i r t s u
  have e (k : Col → Stencil) (lk : Legal k) :=
    Scale.sum_add (f := fun i => D.band a (stem E r t (k i)) X)
      (g := fun i => D.band a (stem E s u (k i)) X) (by legal) (by legal)
  rw [e axis (by legal),e extra (by legal)]
  ring

end

open Stencil

variable {A : Arena topS} {V : A.Obj} {D : Instrument E V}
variable {B : Arena gS} {W : B.Obj} {D' : Instrument E W}
variable {X : V.Pt} {Y : W.Pt} {f g : Fuel} {b : ℝˢ} {a : Audible gS b}

private lemma refrain_quiet
    (quiet : ∀ r t, g.Has r t → ∀ i j, D'.note (tiltNote (peg E r i) j) Y = 0) :
    D'.refrain a Y g = 0 := by
  rw [refrain,band_total_apply]
  refine (g.total_congr (h := fun _ _ => 0) ?_).trans (by cases g using Fuel.cases <;> simp)
  intro r t h
  simp only [pen,band_scale,Loss.smul_apply,band_sum_apply,band_atom,quiet r t h,
    Scale.sum_const,mul_zero]

theorem relief_burn
    (quiet : ∀ r t, g.Has r t → ∀ i j, D'.note (tiltNote (peg E r i) j) Y = 0)
    (stems : ∀ s, Sound gS s →
       Relief (D.lyric (topAudible 0) X f s) (D'.lyric a Y g s)) (c) :
    Relief (D.cost (.burn f c) X) (D'.band a ((Tag.burn g c).score E) Y) := by
  simp only [cost,dense,Tag.score_burn,band_scale,Loss.smul_apply,ballad,refrain_quiet quiet]
  apply Relief.scale (adjust_mod _)
  apply Relief.add
  · apply Relief.scale (by trop)
    apply Relief.add
    · apply Relief.scale (by trop)
      apply Relief.sum
      · legal
      · legal
      intro i; exact stems _ (axis_sound ..)
    · apply Relief.sum
      · legal
      · legal
      intro i; exact stems _ (extra_sound zone_gS _)
  · unfold refrain; rtrop

end Instrument
end OAI.NumberTheory.RankCircuits.Harp
