module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Lake.Bridge.Lantern
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Dial

/-!
# Boundary on the graph; the vertical divisor for a fare
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC

open Shape Scene

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}

open _root_.CategoryTheory AG Space Ordnance

variable {D : Ordnance S} {f : Fan S} {e : Season f F} {X : D.PeakBody f}
open Deck
namespace Lake.Bridge
variable (b : Bridge X) {A : R.Alg}

def halo := X.P.hyper.pull b.discGD

def wick : b.halo.sheaf.val.Sec :=
  (f.boundary.pull X.P.dir).pull b.π

lemma wick_inv : b.halo.sheaf.Inv b.wick := fun _ _ _ _ h => X.sound.fixed (h.push b.discGD)

lemma wick_coeff (y : b.deck.space A) {z} (rep : f.Represents z (X.P.dir.app (b.π.app y))) :
    ∃ g : b.halo.val.Frame y, g.coeff (b.wick.eval y) = z.u ^ f.w.D := by
  obtain ⟨g,e⟩ := boundary rep
  exact ⟨⟨g.coeffL⟩,e⟩

lemma wick_frame ⦃A : R.Alg⦄ (y : b.deck.space A) (hy : IsUnit (b.deck.bareParam.val y)) :
    b.halo.val.IsFrame (b.wick.eval y) := by
  let x := b.π.app y
  have u : IsUnit (temp X x) := (generic_unit _).mp fun p =>
    (generic_point _ _).mpr (fun m => p.isPrime.ne_top (p.asIdeal.eq_top_of_isUnit_mem m hy))
  have eq := (b.calm.mem x u _).mp y.property
  obtain ⟨g,e⟩ := b.wick_coeff y (eq.symm ▸ sail_rep f u _)
  apply QC.Line.IsFrame.of_pair_unit g.coeffL.toLinearMap
  change IsUnit (g.coeff _)
  rw [e]
  exact ((sprout_unit f u).map (CC.proj _)).pow _

def lamp : VLine b.deck.bareParam :=
  VLine.ofSec b.wick_inv b.wick_frame

lemma extends_lamp : b.lamp.Extends b.wick :=
  VLine.extends_ofSec b.wick_inv b.wick_frame

def glow : VDivR b.deck.bareParam :=
  f.unitSlope • RealCoeff.of b.lamp.div

lemma halo_lit (k : b.k.Exact) {C : Scene S F} (ct : b.deck.Activation X.r C) :
    b.spar.Contributes ct (EPicR.pull b.projection.gdMap X.P.xi) (ct.recite b.glow) := by
  rw [Needle.xi,map_smul,glow,map_smul]
  exact Spar.Contributes.smul _ (b.beam ct _ _ k.boundary b.extends_lamp)

def flame (j : ℝ) (d : VDivR X.farm.param) :=
  j • b.glow - b.torch d

open scoped OnPeak

variable [PlayAPI R] (h : e.Active D.T D.N)

abbrev play : b.deck.Activation X.r e.C := b.perch.play h

lemma glow_loss [VistaAPI S] (a : Cradle e) (d) :
    (b.play h).recite b.glow d a.x a.vec = e.shortfall a.site := by
  obtain ⟨p⟩ := exists_pin h a.vec
  have r := (b.perch.flew h d a.x a.vec).rep h p
  let y := (b.play h).pt d a.x a.vec
  obtain ⟨g,eq⟩ := b.wick_coeff y r
  rw [glow,map_smul,short_eq h a p]
  change f.unitSlope * ((b.play h).recite _ _ _ _) = _
  erw [Activation.recite_of_div,VLine.Extends.height (env F) b.extends_lamp _ g,eq]
  change f.unitSlope * (-Real.log ‖p.u ^ f.w.D‖ / 1) = stretch e p.u
  have ne := (Nat.cast_pos (α:=ℝ)).mpr f.w.posD
  rw [norm_pow,Real.log_pow,Fan.unitSlope,stretch]
  field_simp

lemma torch_survey (a : Cradle e) (d m) :
    (b.play h).recite (b.torch m) d a.x a.vec = X.dome.survey e d a.site m := by
  rw [b.perch.survey h d a (b.perch.flew ..)]
  exact VDivR.eval_pull (env F) ((b.play h).bare_ne d a.x a.vec) b.discGD b.away m

lemma flame_fare [VistaAPI S] (a : Cradle e) (d j m) :
    (b.play h).recite (b.flame j m) d a.x a.vec = -X.dome.fare e d j m a.site := by
  rw [Dome.fare,neg_sub,← b.glow_loss h a d,← b.torch_survey h,flame,map_sub,map_smul]
  rfl

lemma pay (rows : X.farm.param.Rows) (k : b.k.Exact) (j m) :
    b.spar.Contributes (b.play h)
      (EPicR.pull b.projection.gdMap (j • X.dome.xi - X.farm.cl m))
      ((b.play h).recite (b.flame j m)) := by
  rw [map_sub,map_smul,flame,map_sub,map_smul]
  exact b.contributes_sub _ ((b.halo_lit k _).smul j) (b.spark _ rows k m)

end Lake.Bridge
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC
