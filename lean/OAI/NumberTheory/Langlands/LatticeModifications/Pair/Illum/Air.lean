module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Beamlet.Playing
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.East
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Price
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Peer
import OAI.NumberTheory.Langlands.LatticeModifications.Certify
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.LabOps

/-! # Air for unary viewing -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false


open DG
variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
variable {f : Starlight} {F : Face} {m : f.records I}
variable {O : Objective (f.years I) U F m}

open _root_.CategoryTheory Probe
variable {g : Focus O} {d : ℕ}


structure Frames (g : Focus O) (d : ℕ) : Prop extends Clear g d where
  films : g.Films
  lens : Nonempty (Lens g)

namespace Routes

variable {a : O.Scope}
variable (r : Routes O d)
include r

omit [Db.Law] in
lemma strip {x c} (hx : O.head.live x c)
    (q) (p : O.L.Pos (Lab.qr q)) :
    ∃ v b, O.head.live v b ∧ ∃ t : Track O d x c v b, t.s.dir () = q := by
  obtain ⟨v,b,y,l⟩ := r.head.surj q
  have vp : O.head.pos v b := by unfold Heading.pos; rw [l]; exact p
  have live := r.head.live_of_pos y vp
  obtain ⟨t⟩ := r.tracks (r.head.bright hx).1.supports live (a := c)
  exact ⟨_,_,live,t,t.dir.trans l⟩

omit [Db.Law] in
lemma wide {x c} (hx : a.Allows x c) : ∃ i : a.Eye, i.w = x ∧ i.fee = c := by
  obtain ⟨t⟩ := r.tracks (r.head.bright hx.live).1.supports hx.live (a := c)
  have width : O.w (t.token 0) = x := (t.width 0).trans (by simp)
  have yaw : O.fee (t.token 0) = c := (t.yaw 0).trans (by simp)
  exact ⟨⟨t.token 0,t.calibr.rank _,by rw [width,yaw]; exact hx⟩,width,yaw⟩


variable [CanvasLaw] [Price.InitialAPI] [GridAPI] [Stock.StepLaw]
open Lab Filter

lemma perspective (v : Frames g d) (w : f.W.Inert) : Perspective g where
  sharp := v.sharp
  films := v.films
  lens := v.lens
  peer := g.pier v.valid.rich.toRanked
  finite := g.finite
  charge := Illum.charge v.toClear
  wide := r.wide
  prints t b h := b.prints v.films w t h
  fits t b h := t.fits b h v.toClear v.films w
  rooms {a} u b := by
    let h := Plate.height d
    have hh := Plate.height_pos d
    obtain ⟨p,hp⟩ := (Plate.here d).get
    obtain ⟨q,pos⟩ := exists_qpos O.L
    refine ⟨d,p,Album.rooms_at (φ := atTop) (fun n => O.venue.P.price (east h q n)) ?_⟩
    intro i
    have bench : O.venue.P.Bench d := v.valid.bench O.c
    filter_upwards [east_close bench (by exact_mod_cast hh : (0:ℝ) < h) pos
        (-Lab.qr (O.label i.p)) (by norm_num : (0:ℝ) < 1/1000)]
      with n ⟨np,hz,near⟩
    obtain ⟨x,c,l,t,e⟩ := r.strip i.ok.live _ np
    have safe := (t.safe r u i.ok l).on p
    have cost : t.price h = east h q n + rc (-Lab.qr (O.label i.p)) := by
      rw [Beamlet.price, radial_price,e,t.origin]
      rfl
    rw [← cost] at hz near
    refine ⟨_, t.fits b safe v.toClear v.films w ⟨h,hh,hp,hz,near⟩, p.zero,?_⟩
    let j := Beamlet.tile safe p.zero
    refine g.pier (p := i.p) (q := j.p) v.valid.rich.toRanked ?_
      (i.rank.trans j.rank.symm)
    change O.head.label _ _ =
      O.head.label (t.w (p.grade p.zero)) (t.fee (p.grade p.zero))
    rw [t.width,t.yaw,p.grade_zero,zero_smul,zero_smul,add_zero,add_zero]

end Routes

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
