/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Por.Glass
public import OAI.NumberTheory.RankCircuits.Por.Scaling
public import OAI.NumberTheory.RankCircuits.Assembly.Dart

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Por

open Growth NSA St MeasureTheory Velo


open Square ScaleSeq Igneous Freeze HX HX.Obj Assembly
open Pas (Deck Across)
set_option synthInstance.maxSize 4096

variable [PlaceAPI]
  {z : Archive} {F : Cab z} {ξ ε : ℝˢ} {r : Grove}

variable (F)

/-- Rectangular gauge, squared distance. -/
def pointer (p : Aperture) (a) (x) :=
  (p.φ z.main a (F.dart a x)).nd (p.φ z.main a (F.lamp a y₀)) ^ 2

/-- Bar gauge at the aperture depth (no alignment required). -/
def probe (p : Aperture) (a) (x) :=
  (z.main.barDy a p.p .canon (p.depth z.main) (F.dart a x)).nd
    (z.main.barDy a p.p .canon (p.depth z.main) (F.lamp a y₀)) ^ 2

@[legal] lemma legal_pointer : Legal (pointer F) := by unfold pointer; legal
@[legal] lemma legal_probe : Legal (probe F) := by unfold probe; legal

variable {F}

lemma Span.dart (s : Span F ξ ε) (a x) :
    s.wave a x = (F.dart a (x*ε)).scale ε⁻¹ s.mod := by
  rw [s.wave_eq,angle,Cab.dart,mul_assoc]


open Filter
open scoped Topology

namespace Stage.Cruise

variable {S : Stage F ξ ε r} {C : ℝ} (q : S.Cruise C)
  {x : ℝˢ} (l : x ≼ 1) (i : ℤ) {h w : ℝˢ}

include q
lemma pointer_st (W : Size w ε) (H : Size h ε) {a}
    (ha : r.Tag ε i a) (f : (r.pane w h).Fits z.main a) :
    HasSt ((pointer F (r.pane w h) a (x*ε)).val/ε^2)
      ((S.rect W H).pace (Token.tap i x l)) := by
  rw [pointer,← sq_scale _ _ S.e.1 S.mod,f.φ_eq, ← CutMap.map_scale, ← CutMap.map_scale,
      ← f.φ_eq,← S.dart]
  exact q.glass l i W H ha f

lemma probe_st (W : Size w ε) (H : Size h ε) {a} (ha : r.Tag ε i a) :
    HasSt ((probe F (r.pane w h) a (x*ε)).val/ε^2)
      ((S.bar ha H).pace (Token.tap i x l)) := by
  rw [probe,← sq_scale _ _ S.e.1 S.mod,(S.ok W H).depth]
  rw [S.dye_eq,S.dye_eq, ← CutMap.map_scale, ← CutMap.map_scale, ← S.dart,
      S.dye_wave ha H l]
  rw [show (F.lamp a y₀).scale ε⁻¹ S.mod = S.cold a from rfl,S.dye_base ha H]
  exact (q.bar_fin l ha H).st
