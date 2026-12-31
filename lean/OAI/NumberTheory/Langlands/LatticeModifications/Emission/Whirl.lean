module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Spin
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
public import OAI.NumberTheory.Langlands.LatticeModifications.Look
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Chrono
import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Gauge
import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Curl
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Hedge.Ripple

/-!
# Shrinkage by dust drifting
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open Supply PIT Filter ArithmeticShtukas.Galley _root_.CategoryTheory DG
open scoped Ac

namespace Years

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {I : Type}
  {S : Theme I} {x : Years K S} {U : UFrame I} {a b : x.Layouts}
variable {p : x.Buttons} {s : ℕ → ℕ} {c : Seal.Mode} {F : Face} {m : S.Records}

theorem Grown.hasDrift [SealLaw] [CastLaw] [CanvasLaw] [DayLaw]
    (h : x.Grown U p s F m) (c : Seal.Mode) : x.HasDrift U c F m := by
  obtain ⟨_,ha⟩ := h
  have : U.CI := by
    obtain ⟨k,hk⟩ := ha.decks.nonempty
    exact (ha.decks.valid.tempo k hk).ci
  intro ν w
  let H := (x.stage U).hedge m F
  obtain ⟨r⟩ := H.spray ν rfl w (fun _ => Bench.gauges _ _)
  exact Scene.curl (ha.lights c).ready (atTop (α := Dust (x.machine m) U))
    (Hedge.ripple r (w.twirls F m) (ha.prod.tender c))

end Years

theorem realizeShrink [SealLaw] [CastLaw] [CanvasLaw] [DayLaw] [EnlargeLaw] :
    ShrinkLaw where
  valid h c := h.of_drift (h.large.hasDrift c)

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
