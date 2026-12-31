module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill.FeedAbacus
public import OAI.NumberTheory.Langlands.Price.InitialAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Matinee
import OAI.NumberTheory.Langlands.BenchNear
import OAI.NumberTheory.Langlands.Price.Compare

/-!
# Taking readings in the full price cone
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

-- Speeds up defeq of projected categories.
set_option backward.isDefEq.lazyProjDelta false

open _root_.CategoryTheory DG Lab Probe

variable {ι σ : Type} {L : Lab ι} {b : ℕ} [CanvasLaw]

theorem Studio.Valid.shadow_band [Price.InitialAPI] {U : Studio ι}
    (h : U.Valid L b) {r} {Y : Mint U.heart} (y : Y.Good r)
    (i : U.seed.Obj) {f} {z} (hz : z ∈ U.test.cone.tube) :
    ((U.test.venue Y.metal.price f).P.price z).Ioc
      (-1 - (4*b+1)) (1 + (4*b+1)) ((U.shadow Y).obj i) := by
  obtain ⟨_,_,_,_,P,c,u⟩ := h.plank
  obtain ⟨_,p,q⟩ := h.shadow_beam y P
  obtain ⟨w,hw,hi⟩ := p.tiny y.metal c (fun _ : Unit => (U.shadow Y).obj i)
    (fun _ => (PrismLaw.clean _ y.metal).lit (u.positive Y) (q.some.vertex i)) one_pos
  have d := ((h.priced y).bench.disp (h.inside hw) hz).sends.strict (lt_add_one _)
  exact ⟨d.high (hi ()).1,d.low (hi ()).2⟩

namespace PIT.Playbill

variable {I D : Type} [AddCommGroup D] {M : Machine I} {B : Playbill M D ι}
  [Fintype σ] {d : σ → ℕ} {s : Stencil σ ι}

/-- The master feeds its own master mint, with any calibrated ruler and default stamp. -/
theorem Stocked.ruler_light [CastLaw] [Test.RFLaw] (h : B.Stocked b)
    {r} {Y : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Mint B.reader.heart} (y : Y.Good r) {f}
    {t : Ruler M D (Line ℚ d)} (k : t.Calibrated B.edict s) :
    ∃ j, Light.Softly (B.test.venue Y.metal.price f) j s 1 ∧
      Light.Draws j (((Abacus.mk B.stamp t).roll B).post Y.up) (B.studio.shadow Y) := by
  have u := (h.cast.abacus k.toRuns).post Y.up
  exact ⟨_, k.pencil.softly _ h.rich,
    ⟨(k.pencil.draws _ (h.correct.shadow y)).some.restrict u⟩⟩

end PIT.Playbill
end OAI.NumberTheory.Langlands.LatticeModifications
