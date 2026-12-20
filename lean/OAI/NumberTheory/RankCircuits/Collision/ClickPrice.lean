/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Click
public import OAI.NumberTheory.RankCircuits.Collision.PitchPlay
public import OAI.NumberTheory.RankCircuits.Collision.Cross

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
set_option synthInstance.maxSize 4096


open Arena
variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V W : C.Obj}
variable {X Y Z T : V.Flag}

open Prism Por Velo MeasureTheory

lemma center_product (c : Car V) {f g : Label} (p : PL f) (q : PL g)
    (x : ∫ z, f z ∂c.law = 0) (y : ∫ z, g z ∂c.law = 0) (d e : ℝ) :
    d*e + (∫ z, f z * g z ∂c.law) =
      (∫ z, (f z + -d)*(g z + -e) ∂c.law) := by
  have i := (c.plane.product p q).integrable
  have j := (c.plane.mean p).integrable.const_mul e
  have k := (c.plane.mean q).integrable.const_mul d
  have t z : (f z + -d)*(g z + -e) = d*e + ((f z * g z) - e*f z - d*g z) := by ring
  simp_rw [t]
  have ij : Integrable (fun z => f z * g z - e*f z) c.law := i.sub j
  have all : Integrable (fun z => f z * g z - e*f z - d*g z) c.law := ij.sub k
  rw [integral_add (integrable_const _) all, integral_sub ij k,
      integral_sub i j, integral_const_mul, integral_const_mul, integral_const_mul,x,y,integral_const]
  simp [Car.law]

variable {c : Car V}
variable {L H : Slope V} {P Q : Phrase}
variable {x y : ℝ} {u v : Label} {i j : lane}

lemma Reading.price
    (l : Reading L c P i x u Y) (h : Reading H c Q j y v Z)
    (base : c.Seen 0 X) (cross : 0 ≤ L.flag.npair H.flag) :
    G.ofReal (P.D*Q.D + ∫ z, P.tone i x (u z) * Q.tone j y (v z) ∂c.law) ≤ₐ[2]
      click X (tilt P.D Y) (tilt Q.D Z) := by
  rw [center_product c l.glint.pl h.glint.pl l.mean h.mean]
  exact (l.glint.shift _).polar (h.glint.shift _) l.silent h.silent cross base

end OAI.NumberTheory.RankCircuits.Collision
