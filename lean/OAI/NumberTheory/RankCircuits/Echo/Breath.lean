/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Echo.Reeded

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup
open NSA HX Growth Square HX.Obj Square.Aperture Square.Curve
open scoped Square.CastFees HX.Sizes
set_option synthInstance.maxSize 4096


variable {z : Station} {k : Setup z}

open Prism

namespace Scene

variable {f : Scene k}

/-- Vote has no mean drift on either measure. -/
def Held (f : Scene k) (l : Side z) : Prop :=
  l.y.ntr - l.L.ntr ≺ z.G.res f.h ∧
  (z.weave l.s l.y).ntr - (z.weave l.s l.L).ntr ≺ z.G.res f.h

namespace Pair

private def plain (l : Side z) (u : Slot) :=
  z.G.res u.mu * ((l.base u).ntr - (l.vote u).ntr)

private def weft (l : Side z) (u : Slot) :=
  z.G.res u.nu * ((z.weave u (l.base u)).ntr - (z.weave u (l.vote u)).ntr)

variable {l r : Side z}

private theorem plainChart (a : f.Face l) : f.Charted l.s (plain l) :=
  ((a.base.tr a.good).sub (a.vote.tr a.good)).rewrite fun _ => (mul_sub ..).symm

private theorem weftChart (a : f.Face l) : f.Charted l.s (weft l) :=
  ((a.base.weave_tr a.good).sub (a.vote.weave_tr a.good)).rewrite fun _ => (mul_sub ..).symm

private theorem atCell {u} (h : f.SmallMeans l u) (s : Sized f.ε f.ξ u) :
    plain l u ≺ z.G.res u.nu * z.G.res f.h ∧
    weft l u ≺ z.G.res u.nu * z.G.res f.h := by
  have i : 0 < z.G.res u.nu ∧ z.G.res u.mu ≼ z.G.res u.nu := by xrtrop only [s]
  unfold plain weft
  xtrop only [i,h.1,h.2]


private theorem full (a : f.Face l)
    (p : plain l l.s ≺ z.G.res f.ε * z.G.res f.h)
    (w : weft l l.s ≺ z.G.res f.ε * z.G.res f.h) :
    f.Held l := by
  have i : z.G.res f.ε ≼ z.G.res l.s.nu ∧ z.G.res f.ε ≼ z.G.res l.s.mu := by
    xrtrop only [a.size]
  simp only [plain,weft,Side.base,Side.vote,z.arcFlags_self a.live] at p w
  unfold Held
  xtrop only [p,w,i]

theorem held (p : f.Pair l r) : f.Held l ∧ f.Held r := by
  obtain ⟨a,b⟩ := p.small (plainChart p.left) (plainChart p.right) fun _ _ c => by
    obtain ⟨x,y⟩ := c.sizes p.left.size p.right.size
    exact ⟨(atCell (p.means c).1 x).1,c.ratio.nu ▸ (atCell (p.means c).2 y).1⟩
  obtain ⟨u,v⟩ := p.small (weftChart p.left) (weftChart p.right) fun _ _ c => by
    obtain ⟨x,y⟩ := c.sizes p.left.size p.right.size
    exact ⟨(atCell (p.means c).1 x).2,c.ratio.nu ▸ (atCell (p.means c).2 y).2⟩
  exact ⟨full p.left a u,full p.right b v⟩

end Pair
end Scene
end OAI.NumberTheory.RankCircuits.SQ.Setup
