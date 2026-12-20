/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Echo.Bounce

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup
open NSA HX Growth Square HX.Obj Square.Aperture Square.Curve
open scoped Square.CastFees HX.Sizes
set_option synthInstance.maxSize 4096


variable {z : Station} {k : Setup z}

private theorem close_nd {m G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj} {X Y : V.Flag}
    (g : m ≤ G) (v : V.Spacious m) (x : X.Fits m) (y : Y.Fits m)
    (e : ∀ t, X.cut t ≡ₐ[m] Y.cut t) :
    X.nd Y =ₐ[G.res m.v] 0 := by
  have h : X.nd₁ Y =ₐ[G.res m.v] 0 := by
    rw [Flag.nd₁_eq]
    layer t
    by_cases p : m.Mod t
    · right; xrtrop only [p,g,v,(e t).1.tiny,(e t).2.tiny]
    left
    rw [x.far p,y.far p]; simp
  xrtrop only [(x.tiny_nd_iff y).mpr (by xrtrop only [g,h]),g]

namespace Fund

variable {m : Scale} {Z : k.space.Flag}

/-- Spot chamber image with trace, neutrality, and owed fund. -/
structure Spot (r : Aperture) (f : k.Fund m r.p r.w Z) (Y : k.space.Flag)
    (B A : (r.chamber z).Flag) : Prop where
  trace : A.ntr =ₐ[z.G.res m.v] Z.ntr
  base_trace : B.ntr =ₐ[z.G.res m.v] Y.ntr
  close : A.nd B ≤ₐ[z.G.res m.v] 2 * Z.nd Y
  neutral {P} : Prism.Suffix m r P → A.npair P =ₐ[z.G.res m.v] B.npair P
  owes {s V} : r.Fits z s → V.Fits m → k.Receives s Z V →
    A.over (r.φ z s V) ≤ₐ[z.G.res m.v] f.grant r.a r.b * z.G.res r.w


variable [Soundness] {Y : k.space.Flag} {y : ∀ s, (z.X s).Flag}

theorem spot {r} (f : k.Fund m r.p r.w Z) (d : k.Backdrop m Y y)
    (a : Solid r z m) (n : r.b ≤ 2*r.a) (h : r.h ≤ 1)
    {s} (hs : s.Good k.f) (fit : r.Fits z s) :
    ∃ A, Spot r f Y (r.φ z s (y s)) A := by
  obtain ⟨u,V,c⟩ := f.bounce a.ok.shell a.2.2.2.2.2.2 n
  have h0 : 0 ≤ r.h := by trop only [a]
  have l : r.Backlit z m u := c.backlit.crop h0 h
  let A := r.φ z u V
  let B := r.φ z s (y s)
  let W := r.φ z u (y u)
  have g := f.range
  have yu : (y u).Fits m := (d.boxes u).fits (by trop only)
  have i := d.portrait c.good
  have close : W.nd B =ₐ[z.G.res m.v] 0 :=
    close_nd (by trop only [g]) (a.spacious l.2.1) (l.fits.φFits yu)
      (fit.φFits ((d.boxes s).fits (by trop only))) (d.compat a c.good hs l.fits fit)
  change ∃ A, Spot r f Y B A
  refine ⟨A, ?_, ?_, ?_, ?_, ?_⟩
  · unfold A
    xrtrop only [l.ntr a c.fits,(c.portrait.dist c.good).ntr,g]
  · have t : W.ntr =ₐ[z.G.res m.v] Y.ntr := by
      unfold W
      xrtrop only [l.ntr a yu,(i.dist c.good).ntr,g]
    trop only [t,close,(W.abs_ntr_sub_le_nd₁ B).trans (W.nd₁_le_nd B)]

  · have t : A.nd W ≤ₐ[z.G.res m.v] V.nd (y u) := l.nd a c.fits yu
    xrtrop only [A.nd_triangle W B,t,close,c.portrait.nd_le c.good i,g]
  · intro P p
    have eq : A.npair P =ₐ[z.G.res m.v] W.npair P := by
      rw [A.npair_comm,W.npair_comm]
      unfold A W
      trop only [l.neutral a c.fits p,l.neutral a yu p]
    xrtrop only [W.abs_npair_sub B P,p.1.nnorm,g,eq,close]
  · intro _ _ q v b
    exact c.owes (h := r.h) ⟨c.solid.ok,by dsimp only; trop only [a,h]⟩ q v b

end Fund
end OAI.NumberTheory.RankCircuits.SQ.Setup
