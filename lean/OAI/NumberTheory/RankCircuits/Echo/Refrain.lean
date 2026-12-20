/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Echo.Reeded
public import OAI.NumberTheory.RankCircuits.Echo.Flute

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

/-- Weighted radial statistic. -/
def Intoned (f : Scene k) (s : Slot) (F : Slot → z.G.R) :=
  f.Charted s (fun u => z.G.res u.nu * F u)

namespace Intoned

variable {s : Slot} {F G : Slot → z.G.R}


theorem add (l : f.Intoned s F) (r : f.Intoned s G) :
    f.Intoned s (fun u => F u + G u) :=
  (Charted.add l r).rewrite fun _ => (mul_add ..).symm

theorem sub (l : f.Intoned s F) (r : f.Intoned s G) :
    f.Intoned s (fun u => F u - G u) :=
  (Charted.sub l r).rewrite fun _ => (mul_sub ..).symm

theorem mul {c : z.G.R} (m : c ≼ₐ[z.G.res f.m.v] 1) (l : f.Intoned s F) :
    f.Intoned s (fun u => c * F u) :=
  (Charted.mul l _ m).rewrite fun _ => mul_left_comm ..

theorem const (g : s.Good f.m) {c : z.G.R} (m : c ≼ₐ[z.G.res f.m.v] 1) :
    f.Intoned s (fun _ => c) :=
  ((Charted.nu g).mul _ m).rewrite fun _ => mul_comm ..

end Intoned

namespace Play

variable {t : f.Play} {l r : Side z} {X : (z.X l.s).Flag} {p : z.G.R}

theorem smallΔ (t : f.Play) : t.Δ ≼ z.G.res f.h := by
  unfold Δ
  xtrop only [t.Z.abs_ntr_sub_le_nd₁ t.Y,t.Z.nd₁_le_nd t.Y,t.close]


theorem intoned (a : f.Face l) (x : t.Presents l X) :
    f.Intoned l.s (t.movement l X) := by
  unfold movement gain
  refine .add (.sub ?_ ?_) (.mul ?_ (.sub (.sub ?_ ?_) (.const a.good ?_)))
  · exact x.probe.weave_sq a.good a.vote
  · exact a.base.weave_sq a.good a.vote
  · unfold Side.ρ
    xrtrop only [a.radius]
  · exact x.probe.weave_tr a.good
  · exact a.base.weave_tr a.good
  · have h : z.G.res f.h ≼ 1 := by xrtrop only
    xtrop only [t.smallΔ,h]

theorem charted (a : f.Face l) (x : t.Presents l X) (m : p ≼ 1) :
    f.Charted l.s (t.leg l X p) := by
  have w : p / (4 * l.ρ) ≼ₐ[z.G.res f.m.v] 1 := by
    unfold Side.ρ
    xrtrop only [a.radius,m]
  have b : 2*p*z.G.res f.η*t.ρ ≼ₐ[z.G.res f.m.v] 1 := by
    unfold ρ
    xrtrop only [m,t.close]
  exact Intoned.add (.mul w (intoned a x)) (.const a.good b)


theorem refrain [Soundness] {Y}
    (pair : f.Pair l r) (x : t.Presents l X) (y : t.Presents r Y)
    (nn : 0 ≤ p) (le : p ≤ 1/4) :
    0 ⪯ₒ[z.G.res f.ε * z.G.res f.h]
      t.leg l X p l.s + t.leg r Y p r.s + t.fund.grant l.s.a l.s.b := by
  have span : l.s.b ≤ l.s.a * f.p.num := by
    rw [mul_comm]
    exact l.s.b_le.trans (mul_le_mul_of_nonneg_right (by xtrop only) l.s.a_pos.le)
  have m : p ≼ 1 := by xtrop only [nn,le]
  have i := pair.budget (charted pair.left x m) (charted pair.right y m)
    (t.fund.grant l.s.a) fun u v c => by
      have s : Shell f.p l.s.a u.b :=
        ⟨l.s.a_pos,c.left.1.trans u.lt.le,c.left.2.1.trans span⟩
      xtrop only [flute pair x y nn le c,t.fund.grows s c.left.1 u.lt.le]
  have start : Shell f.p l.s.a l.s.a :=
    ⟨l.s.a_pos,le_rfl,l.s.lt.le.trans span⟩
  have m : 1 ≼ₐ[z.G.res f.m.v] z.G.res f.ε * z.G.res f.h := by xrtrop only
  xtrop only [i,m,t.fund.nonneg start]

end Play
end Scene
end OAI.NumberTheory.RankCircuits.SQ.Setup
