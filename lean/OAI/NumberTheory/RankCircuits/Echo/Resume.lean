/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Echo.Scroll

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup
open NSA HX Growth Square HX.Obj Square.Aperture Square.Curve
open scoped Square.CastFees HX.Sizes
set_option synthInstance.maxSize 4096


variable {z : Station} {k : Setup z}

namespace Scroll

variable {p : HPrime} {w : ℝˢ} (u : Scroll k p w)
variable {U : k.space.Sub} {C : ℝˢ}

theorem fixedTurn (i) (h : k.Fixed U) :
    (z.ver k.B (u.turn i)).preimage U ≡ₐ[k.J] U := by
  have a : (z.ver k.B (u.turn i)).image U ⊆ₐ[k.J] U :=
    h _ (show k.J.Mod (z.price (u.turn i)) by trop only [u.price i])
  have inj := (z.ver_full k.live_B (show z.Cheap (u.turn i) by trop only [u.price i])
    (Station.Radix.fullPow ..)).1
  have b := a.eq_of_approx_dim (by rw [inj.dim_image]; trop)
  have c := b.pre (z.ver k.B (u.turn i))
  rw [inj.preimage_image] at c
  exact c.symm

theorem restart (i) (h : k.Fixed U) :
    u.draw i U ≡ₐ[k.J] k.source (u.v i) U := by
  rw [draw_apply,embed,k.source_preimage (u.pass i)]
  exact (u.fixedTurn i h).pre _

theorem land [Soundness] [Tight] (i) (h : k.Clean C U)
    {s : Slot} (hs : s.Good k.f) {V} (v : k.Depicts s U V) :
    (z.ev s (u.v i)).image (u.draw i U) ⊆ₐ[k.f] V :=
  (((u.restart i h.fixed).1.weaken_eye (by trop)).im _).trans
    (v.ev_source hs h (u.filament i).1 (u.filament i).2)


open Curve.Bundle in
theorem moderate [Tight] (i) (h : k.Clean C U) :
    z.r.Mod ((z.sec (u.v i)).d (u.draw i U)) := by
  let V := k.source (u.v u.n) U
  have arrow : (z.sec (u.v i)).Arrow (z.sec _) (u.embed i) _ := z.sec_arrow (u.pass i)
  have a := arrow.grade ⊤ V
  rw [d_top,z.sec_vol,Hom.stop,top_inf_eq] at a
  have m : k.W.Mod ((z.sec (u.v u.n)).d V) := u.span.1.mod_degree h
  rw [draw_apply]
  change z.r.Mod ((z.sec (u.v i)).d ((u.embed i).preimage V))
  xrtrop only [a,m,z.sec_upper ((u.embed i).preimage V),
    z.sec_upper ((u.embed i).pass ⊤ V)]

theorem read (h : k.Fixed U) {i} (hi : i < u.n) :
    k.source w U ⊆ₐ[k.J] (u.step hi).headGrade (u.draw (i+1) U) := by
  have eq := k.source_one (u.step hi).head (u.step hi).width (by trop only [u.step hi]) U
  rw [←eq,(u.step hi).headGrade_apply]
  exact ((u.restart _ h).2.trans (LeAt.of_le le_sup_right)).pre _


end Scroll

/-- A source-complete center and its width-w version. -/
structure Pilot (k : Setup z) (w : ℝˢ) (X : k.space.Flag) (A : (z.V w).Flag) : Prop where
  fixed : k.FixedFlag X
  paid (t) : k.W.Tiny (k.debt (X.cut t))
  fits : A.Fits k.f
  cut (t) : A.cut t ≡ₐ[k.f] k.source w (X.cut t)

namespace Scroll

variable {p : HPrime} {w : ℝˢ} (u : Scroll k p w)

include u in
theorem fwidth : k.Filament w := by trop only [u.pos,u.small]

variable [Tight] {X : k.space.Flag} {A : (z.V w).Flag}

theorem centerHead (h : k.Pilot w X A) {i} (hi : i < u.n) (t) :
    A.cut t ≡ₐ[k.f] (u.step hi).headGrade (u.draw (i+1) (X.cut t)) := by
  let U := X.cut t
  let ρ := U.dim / z.G.res k.len
  have src {v} (hv : k.Filament v) :
      (k.source v U).dim =ₐ[z.G.res k.W.v] z.G.res v * ρ := by
    have m : k.W.Tiny (k.loss v U) := hv.lossTiny (h.fixed.cut t) (h.paid t)
    have e : k.loss v U = z.G.res v * ρ - (k.source v U).dim := k.loss_eq hv.width U
    rtrop only [m,e]

  have d (i) : (u.draw i U).dim =ₐ[z.G.res k.W.v] z.G.res (u.v i) * ρ := by
    have e := u.restart i (show k.Fixed U from h.fixed.cut t)
    rtrop only [e.approx_dim,src (u.filament i)]
  refine (h.cut t).trans ?_
  have l := u.read (show k.Fixed U from h.fixed.cut t) hi
  apply (l.weaken_eye (by trop)).eq_of_approx_dim
  have s := (u.step hi).fork.dim (u.draw (i+1) U)
  rw [u.tail hi] at s
  have t : z.G.res (u.v (i+1)) * ρ = z.G.res w * ρ + z.G.res (u.v i) * ρ := by
    rw [(u.step hi).sum,Scale.res_add (by trop only [u.small]) (by trop only [u.filament i]), add_mul]
  rtrop only [s,t,src u.fwidth,d i,d (i+1)]

end Scroll
end OAI.NumberTheory.RankCircuits.SQ.Setup
