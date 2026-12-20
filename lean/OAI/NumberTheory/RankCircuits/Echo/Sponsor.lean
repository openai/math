/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Echo.Fund

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup
open NSA HX Growth Square HX.Obj Square.Aperture Square.Curve
open scoped Square.CastFees HX.Sizes
set_option synthInstance.maxSize 4096


variable {z : Station} {k : Setup z}

variable [Soundness] [Tight]

open Eng

variable {m : Scale} {ε lam : ℝˢ} {X Y Z : k.space.Flag}

private theorem can {s} (good : s.Good k.f) {c} (clean : k.CleanFlag c Z) (fits : Z.Fits m) :
    ∃ V, k.Portrait s Z V ∧ k.Receives s Z V ∧ V.Fits m := by
  let M : CutMap k.space (z.X s) :=
    { toFun := k.loose s
      legal := by legal
      mono := k.loose_mono s
      top := k.loose_top good
      bot := k.loose_bot s }
  have d : k.Portrait s Z (M.map Z) :=
    ⟨clean.fixed.fits, clean.fixed.fits.map M, fun t => by
      rw [M.cut_map]
      exact Tight.loose good (clean.cut t)⟩
  exact ⟨_,d,d.receives good clean,fits.map M⟩

theorem LitFrom.sponsor (l : k.LitFrom m ε lam X Y)
    (g : m < k.g) (e : ε ≼ 1)
    {p w} (hp : z.Has p) (pm : m.Mod p.num)
    (wp : 0 < w) (we : w ≤ ε) (wm : m.Mod w⁻¹)
    {c} (clean : k.CleanFlag c Z) (box : Z.box (20*m.v)) :
    ∃ f : k.Fund m p w Z,
      f.balance.val ≤ₐ[m.v] prox k lam X Z - prox k lam X Y + ε ^ 3 := by
  obtain ⟨nn,lim,L⟩ := l
  obtain ⟨A,h,price⟩ := L w wp we wm

  obtain ⟨I,F,i,fb,backs,t⟩ := h.rebate (c := z.G.res lam / 2) hp wp
    (by trop only [wp,we,e]) (by trop only [wm,g])
    (by xrtrop only [nn,lim]) (by xrtrop only [lim]) clean box
  have M : m.Mod (20*m.v) := by trop only
  refine ⟨⟨I,g,⟨hp,by trop only [wp,we,e]⟩,pm,⟨wp,by trop only [wp,we,e],wm⟩,
    box.fits M,i.fits M,backs,fun good => can good clean (box.fits M)⟩, ?_⟩
  change (Z.ntr - I.tr / z.G.res w).val ≤ₐ[_] _
  have s := price F fb
  unfold prox at *
  xrtrop only [s,t,g,lim]

end OAI.NumberTheory.RankCircuits.SQ.Setup
