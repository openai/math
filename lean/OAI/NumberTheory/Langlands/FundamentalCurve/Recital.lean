module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GapMove
public import OAI.NumberTheory.Langlands.Gauge

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SubSat

/-!
# Reading via gap observations

When wires generate, a reading on all coherent objects is determined
by a probe scale and gaps on rational cuts on wires. Here we abstract
this as a criterion (`Recital`) and give a comparison rule along based
maps. We use this for the coherent version of diagonal lengths.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve
open scoped Ac
open ArithmeticIntersections Arith

variable {C : Ac.{0}} [Tensor C] {R S : Arith}

structure Recital (F : TFun C R.B) (c : ℝ)
    (g : ∀ {X}, (F.bundle X).Cut → (F.bundle X).Cut → ℝ) (a : R.C → ℝ) : Prop where
  probe : IsProbe a c
  gap {X} {u v : (F.bundle X).Cut}
    (hu : (F.bundle X).Rational u) (hv : (F.bundle X).Rational v) :
    readGap a ((F.bundle X).sat u) ((F.bundle X).sat v) = g u v

namespace Recital
variable {F : TFun C R.B} {G : TFun C S.B} {c d : ℝ}
    {g f : ∀ {X}, (F.bundle X).Cut → (F.bundle X).Cut → ℝ}
    {k : ∀ {X}, (G.bundle X).Cut → (G.bundle X).Cut → ℝ}
    {a b : R.C → ℝ}

theorem gauge (h : Recital F c g a) {M : R.C} {X} (p : ArrowGauge M (F.bundle X)) :
    a M = c * p.size - g p.u p.v := by
  rw [p.read h.probe, h.gap p.ru p.rv]

theorem precomp (m : BasedTMap F G) (hm : m.Ranked) {r : S.C → ℝ}
    (h : Recital G c k r) :
    Recital F c (fun u v => k (m.cut u) (m.cut v)) (fun M => r (m.c M)) where
  probe := hm.probe h.probe
  gap hu hv := (m.gap_cut h.probe.read hu hv).trans
    (h.gap (m.rational_cut hu) (m.rational_cut hv))

variable [IntervalAPI]

theorem scale (ha : Recital F c g a) (hb : Recital F d f b)
    (gen : F.FormGenerates false) (r : ℝ) (h : d = r * c)
    (e : ∀ {X} (u v : (F.bundle X).Cut), f u v = r * g u v)
    (M) : b M = r * a M := by
  obtain ⟨_,⟨p⟩⟩ := gen.gauge M
  rw [hb.gauge p, ha.gauge p, h, e, mul_sub, mul_assoc]

theorem agree (ha : Recital F c g a) (hb : Recital F c g b)
    (gen : F.FormGenerates false) (M) : a M = b M := by
  obtain ⟨_,⟨p⟩⟩ := gen.gauge M
  rw [ha.gauge p, hb.gauge p]

end Recital
end OAI.NumberTheory.Langlands.FundamentalCurve
