module

public import OAI.NumberTheory.Langlands.LatticeModifications.BallastShadow
public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pawn.Flies
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog.BookArrow
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.DepositAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pawn.Ration

/-!
# The VP array of lights
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pawn

-- Speeds up defeq of projected categories.
set_option backward.isDefEq.lazyProjDelta false

open Supply Emission PIT XP Keel Lab DG Probe

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {p : x.Wide}
  {b : x.Buttons} {n : ℕ → ℕ} (P : Pawn x U F m p)

namespace Fits

variable {P} [Serre.Available.{0}] [Teller.DepositLaw] [CanvasLaw] [CastLaw]
  (h : P.Fits b n) (φ : P.Feasible)
include h

lemma lot (j) : (P.table φ).Lot (F.light n) j := by
  refine ⟨?_, ?_, h.safe j, one_pos⟩
  · exact inferInstanceAs (Finite (P.Q j).ι)
  · have v := (h.fits j).served.polished.toProduction.valid
    exact (v.priced (P.rowHeart j).master.toGood).bench

lemma stock : (P.table φ).Stock (F.light n) :=
  ⟨h.ci, inferInstance, Filter.Eventually.of_forall (h.lot _)⟩

lemma band [Price.InitialAPI] (v) :
    (P.table φ).Band (fun j => (h.fan φ j).obj v) := by
  refine ⟨-1-(4*F.light n+1), 1+(4*F.light n+1), Filter.Eventually.of_forall fun j => ?_⟩
  have s := (h.fits j).served.polished.toProduction.valid
  exact s.shadow_band (P.rowHeart j).master.toGood ((h.parade j).obj v)
    ((P.table φ).M j).base_mem

lemma row_light [Test.RFLaw] {t : P.Spine} (k : t.Tied) :
    ∀ᶠ j in P.J.f, ∃ v l,
      Light.Softly ((P.table φ).A j) l v ((P.table φ).scale j) ∧
      Light.Draws l ((t.vane h j).post (P.rowHeart j).mint.up) (h.fan φ j) ∧
      ∀ z, v.route z = (P.table φ).path j (P.sweep.route z) := by
  filter_upwards [k.row] with j hj
  have s := (h.fits j).served.polished.toStocked
  obtain ⟨l,a,b⟩ := s.ruler_light (P.rowHeart j).master.toGood (f := φ j) hj
  exact ⟨_, l, a, Light.draws_pre b (h.parade j), P.route j⟩

end Fits

end OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pawn
