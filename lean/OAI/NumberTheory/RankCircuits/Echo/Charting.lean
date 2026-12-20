/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Echo.Scene
public import OAI.NumberTheory.RankCircuits.Echo.Ostinato
public import OAI.NumberTheory.RankCircuits.Weave.Sisters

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


/-- A statistic on good subslots with a legal radial primitive. -/
def Charted (f : Scene k) (s : Slot) (F : Slot → z.G.R) : Prop :=
  ∃ A : ℝˢ → z.G.R, Legal A ∧
    ∀ u, u.RadSub s → u.Good f.m →
      A u.b - A u.a =ₐ[z.G.res f.m.v] F u

namespace Charted

variable {s : Slot} {F G : Slot → z.G.R}


theorem fromMass (h : s.RadMass f.m F) : f.Charted s F := by
  have lg : Legal F := h.legal
  refine ⟨s.radCDF F,by legal,fun _ sub _ => ?_⟩
  xrtrop only [h.increment sub, f.range]

theorem of_close (h : f.Charted s F)
    (eq : ∀ u, u.RadSub s → u.Good f.m → F u =ₐ[z.G.res f.m.v] G u) :
    f.Charted s G := by
  obtain ⟨A,lg,i⟩ := h
  exact ⟨A,lg,fun _ u g => by xtrop only [i _ u g,eq _ u g]⟩

theorem zero : f.Charted s (fun _ => 0) :=
  ⟨fun _ => 0,by legal,fun _ _ _ => by xtrop⟩


theorem rewrite (h : f.Charted s F) (eq : ∀ u, F u = G u) :
    f.Charted s G := funext eq ▸ h

theorem add (l : f.Charted s F) (r : f.Charted s G) :
    f.Charted s (fun u => F u + G u) := by
  obtain ⟨A,lg,i⟩ := l
  obtain ⟨B,mg,j⟩ := r
  exact ⟨fun x => A x + B x,by legal,fun _ u g => by xtrop only [i _ u g,j _ u g]⟩

theorem sub (l : f.Charted s F) (r : f.Charted s G) :
    f.Charted s (fun u => F u - G u) := by
  obtain ⟨A,lg,i⟩ := l
  obtain ⟨B,mg,j⟩ := r
  exact ⟨fun x => A x - B x,by legal,fun _ u g => by xtrop only [i _ u g,j _ u g]⟩

theorem mul (l : f.Charted s F) (c : z.G.R) (m : c ≼ₐ[z.G.res f.m.v] 1) :
    f.Charted s (fun u => c * F u) := by
  obtain ⟨A,lg,i⟩ := l
  refine ⟨fun x => c * A x,by legal,fun _ u g => ?_⟩
  rw [←mul_sub,AlmostEq,←mul_sub]
  xtrop only [i _ u g,m]

theorem neg (l : f.Charted s F) :
    f.Charted s (fun u => -F u) := by simpa only [zero_sub] using zero.sub l

theorem nu (g : s.Good f.m) : f.Charted s (fun u => z.G.res u.nu) := by
  have m (x : ℝˢ) : z.G.Mod (-(s.t * (max s.a x)⁻¹)) := by xtrop only [g,f.range]
  refine ⟨fun x => z.G.res' _ (m x),by legal,fun u sub _ => ?_⟩
  unfold Scale.res'
  dsimp only
  rw [←Scale.res_sub (m _) (m _),max_eq_right sub.1,max_eq_right (sub.1.trans u.lt.le),
    Slot.nu,sub.t,mul_sub]
  ring_nf
  xtrop

end Charted

namespace Pair

variable {l r : Side z} (p : f.Pair l r)
include p


variable {F G : Slot → z.G.R}

/-- Cell estimate with extra budget D. -/
theorem budget (left : f.Charted l.s F) (right : f.Charted r.s G)
    (D : ℝˢ → z.G.R)
    (cell : ∀ u v, Cell f.ξ l.s r.s u v →
      0 ⪯ₒ[z.G.res u.nu * z.G.res f.h] F u + G v + D u.b - D u.a)
    (legal : Legal D := by legal) :
    0 ⪯ₒ[z.G.res f.ε * z.G.res f.h] F l.s + G r.s + D l.s.b - D l.s.a := by
  obtain ⟨A,la,i⟩ := left
  obtain ⟨B,lb,j⟩ := right
  have amp : 1 ≼ₐ[z.G.res f.m.v] z.G.res f.ε * z.G.res f.h := by xrtrop only
  suffices A l.s.a + B r.s.a + D l.s.a ⪯ₒ[z.G.res f.ε * z.G.res f.h]
      A l.s.b + B r.s.b + D l.s.b by
    xtrop only [this,i _ (.refl _) p.left.good,j _ (.refl _) p.right.good,amp]

  apply sweep_cell (F := fun x y => A x + B y + D x) (ξ := f.ξ) p.bond.ratio
    (by xtrop only [p.left.size])
  intro u v c
  obtain ⟨s,t⟩ := c.sizes p.left.size p.right.size

  have e : z.G.res u.nu ≼ z.G.res f.ε * z.G.res f.ξ ∧
      1 ≼ₐ[z.G.res f.m.v] z.G.res f.ξ := by xrtrop only [s]
  xtrop only [cell u v c,i _ c.left (f.photo.good s),j _ c.right (f.photo.good t),e,amp]

/-- Paired currents small on all cells are small. -/
theorem small (left : f.Charted l.s F) (right : f.Charted r.s G)
    (cell : ∀ u v, Cell f.ξ l.s r.s u v →
      F u ≺ z.G.res u.nu * z.G.res f.h ∧ G v ≺ z.G.res u.nu * z.G.res f.h) :
    F l.s ≺ z.G.res f.ε * z.G.res f.h ∧ G r.s ≺ z.G.res f.ε * z.G.res f.h := by
  have a := p.budget left .zero (fun _ => 0) (fun u v c => by xtrop only [cell u v c])
  have b := p.budget left.neg .zero (fun _ => 0) (fun u v c => by xtrop only [cell u v c])
  have x := p.budget .zero right (fun _ => 0) (fun u v c => by xtrop only [cell u v c])
  have y := p.budget .zero right.neg (fun _ => 0) (fun u v c => by xtrop only [cell u v c])
  have e : 0 < z.G.res f.ε * z.G.res f.h := by xrtrop only
  xtrop only [a,b,x,y,e]

end Pair
end Scene
end OAI.NumberTheory.RankCircuits.SQ.Setup
