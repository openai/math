/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Silent

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
set_option synthInstance.maxSize 4096


namespace Slope
open Por Stairs Velo

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κD : HX.Sig G} {D : HX G κD} {V W : C.Obj} {X Y : D.Obj}

/-- A rendered flag at each end, with matching trace after thinner prefix. -/
structure EchoTick (S : Slope V) (c : Car V) (R : Slope X) (x : Car X)
    (r : ℝˢ) (w : Car W) (a : V ⟶ₕ W) (y : Car Y) (b : X ⟶ₕ Y)
    (f g : Label) : Prop where
  source : S.Tick c r w a
  target : R.Tick x r y b
  replay : ∀ A : W.Flag, w.Seen f A → ∃ B : Y.Flag, y.Seen g B ∧ A.ntr = B.ntr

variable (S : Slope V) (c : Car V) (R : Slope X) (x : Car X)


lemma bridge {m : CutMap V X} (h : Proportional m)
    (lift : ∀ r, StairFrac r → m (S.tail r) = R.tail r)
    {A f g} (p : c.Seen f A) (q : x.Seen g (m.map A))
    (ticks : ∀ r, StairFrac r → 1 ≼ r →
      ∃ (W : C.Obj) (w : Car W) (a : V ⟶ₕ W)
        (Y : D.Obj) (y : Car Y) (b : X ⟶ₕ Y),
        EchoTick S c R x r w a y b f g)
    (t : ℝ) :
    (m.map (adjoin A t S.flag)).nd (adjoin (m.map A) t R.flag) ≺ 1 := by
  refine adjoin_lift h S R lift A ?_ t
  intro i k
  obtain ⟨W,w,a,Y,y,b,z⟩ := ticks _ (part i) k
  obtain ⟨B,d,e⟩ := z.replay _ (z.source.passes.seen p)
  have r := (z.target.passes.seen q).ntr d
  simp only [sub_self,MeasureTheory.integral_zero] at r
  rw [S.signal_readout A i c.volume w.volume z.source.passes.epi z.source.ker,
      R.signal_readout _ i x.volume y.volume z.target.passes.epi z.target.ker,
      h.ntr,e,← mul_sub,sub_sub_sub_cancel_left]
  have l : G.res (frac i) ≼ 1 := by rtrop only [(part i).1,(part i).2]
  trop only [l,(r.eq HasSt.zero).mp rfl]

end Slope
end OAI.NumberTheory.RankCircuits.Collision
