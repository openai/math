module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.ReloadAPI
public import OAI.NumberTheory.Langlands.Price.PhaseDef
import OAI.NumberTheory.Langlands.BUP.Matches.UltraPhase
import OAI.NumberTheory.Langlands.DelayPhase
import OAI.NumberTheory.Langlands.Price.Display

/-! Phase preservation -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open _root_.CategoryTheory DG Emission Supply PIT

set_option backward.isDefEq.lazyProjDelta false

theorem preserved {C D : TriCat.{0}} {P : Price C} {Q : Price D} {F : C ⥤ D}
    (h : P.Display Q F) {X Y} (e : F.obj X ≅ Y) :
    P.phase X = Q.phase Y :=
  MeasureTheory.FiniteMeasure.toMeasure_injective ((P.phaseLaw X).unique (Q.phaseLaw Y)
    fun p => (h.r _ _).symm.trans (Q.r_iso p e))

variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
variable {f : Starlight} {F : Face} {m : f.records I}
variable {O : Objective (f.years I) U F m} {g : Focus O} {e : Spool f U} {a : O.Scope}
variable {d : O.Acc} {k : Mount e g} {r : Lens g} {u : a.Open}

theorem Reload.phase [U.CI] [BUP.Law] (v : Reload d k r u) {z} (hz : z ∈ O.L.tube) :
    Beckons d (fun _ => (O.venue.P.price z).phase) (O.venue.P.price z).phase := by
  intro Y X h
  erw [preserved (v.displays z hz).acc ((v.same.some.app Y).trans h.some)]
  exact ((v.displays z hz).fits.tendsto_phase X).congr (fun _ =>
    (O.venue.P.price z).phase_delay _)


end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
