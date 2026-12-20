/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Tilt
public import OAI.NumberTheory.RankCircuits.Assembly.Swap

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits

open NSA Growth HX HX.Obj Square

set_option synthInstance.maxSize 4096

namespace Assembly

open Square Curve

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {w : Curve C H t}
  {V : C.Obj} {V' : HPrime → H.Obj}
variable {a : w.Bundle V V'}

/-- Raw height in a box. -/
def BoxBench (a : w.Bundle V V') (b : ℝˢ) : Bench V.unitView V.Flag :=
  ⟨Flag.unitPt, fun X => X.box b, a.height⟩

/-- Nonnegative floor for all tests in a slightly larger box. -/
structure Clear (a : w.Bundle V V') (b : ℝˢ) : Prop extends Quiet a where
  large : 1 ≺ b
  pos : 0 < b
  cap : t.r.Mod b
  base : (BoxBench a (2*b)).Floor

variable {P Q : V.unitView.Pt} {b : ℝˢ}

lemma Clear.valid (s : Clear a b) : (BoxBench a b).Floor :=
  fun _ h => s.base _ (Flag.box.mono h (by trop [s.pos]))

lemma Clear.trade (s : Clear a b) (h : ∀ k e, 0 < k → 0 < e → Steers a P Q k e e) :
    (BoxBench a b).Trade (fun X => X.box (b/2)) P Q := by
  intro k e kp ep
  obtain ⟨u,c,t⟩ := h k (e/(2*k+1)) kp (by cash)
  refine ⟨view u,c.mono (by cash),(view u).d,?_⟩
  simp only [BoxBench]
  intro X F x f
  obtain ⟨X',F',g⟩ := t X F (x.fits s.cap) (f.fits (by trop [s.cap]))

  have i : 0 ≤ₐ[2] a.height X' :=
    s.base X' ((g.left.box x).mono (by trop [s.large,s.pos]))
  refine ⟨F', (g.right.box f).mono (by trop [s.large,s.pos]), ?_,?_⟩
  · have j : 2*G.ofReal k*G.ofReal (e/(2*k+1)) ≤ G.ofReal e := by
      simpa only [St.cast_mul,St.cast_ofNat] using (St.cast_le G _ _).mpr
        (show 2*k*(e/(2*k+1)) ≤ e by cash)
    trop only [g.price,i,j]
  · have d := g.y
    rw [Scale.res_std] at d
    change _ ≤ₐ[2] G.ofReal e
    shadow_part G.R at ep
    trop


open Param

structure Thin (a : w.Bundle V V') (b : ℝˢ) (r : ℝ)
    (W : ℝ → Param → V.unitView.Pt) : Prop extends Clear a b where
  hr : 0 < r
  short : ∀ u, Short r (W u)
  ui : ∀ u p q, (W u p).UI (W u q)
  ray (p : Param) (h : p.θ ≠ 0) (t : ℝ) (ht : 0 < t) :
    (BoxBench a b).Moreau (W p.θ (step r p t))
      (L r p / (2*t)) (L r p * (1+Param.b r*t/2))
  recover (p : Param) :
    (BoxBench a (b/2)).Recovery (W p.θ p) (J r p)
  gauge (u : ℝ) (q : Param) (e : ℝ) (he : 0 < e) :
    Gauge a (W 0 q) (W u q) e e

theorem Thin.rig [C.Compact] [w.Graded] {r W}
    (s : Thin a b r W) : Rig r W (BoxBench a b) := by
  refine ⟨s.hr,s.valid,s.short,s.ray,?_,?_⟩
  · intro p
    exact (s.recover p).refine (test:=fun X => X.box b)
      (fun _ h => Flag.box.mono h (by trop [s.pos]))
  · apply Bench.relay (r:=r) (room:=fun X => X.box (b/2)) s.ui s.recover
    intro u q
    exact ⟨s.trade fun _ e k he => (s.gauge u q e he).steers s.toQuiet k,
      s.trade fun _ e k he => ((s.gauge u q e he).steers s.toQuiet k).symm⟩
