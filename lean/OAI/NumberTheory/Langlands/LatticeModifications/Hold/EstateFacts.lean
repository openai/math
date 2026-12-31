module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Estate
public import OAI.NumberTheory.Langlands.LatticeModifications.DykeSpring
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Swell.Summit
public import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Scenery.Stamp
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.AgeFacts
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Production
import OAI.NumberTheory.Langlands.UltralimitLengthConvergence

/-!
# Calibrations in one and two estates
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Emission Supply PIT Cuisine Cache.Freight
open scoped Ac Topology

namespace Hold

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {m : S.Records} {X Y Z : Face}

namespace Staffed

variable (s : Staffed x U m Y)
include s

theorem aboard : Aboard (m.station U Y) (x.lamp m) := by
  obtain ⟨_, _, _, a⟩ := s
  exact a.aboard

theorem canon : Mast x U m Y (x.scenery.stamp m Y) := by
  obtain ⟨_, _, _, a⟩ := s
  exact ⟨rfl, (a.scenery.final a.decks).1⟩

theorem scenery : x.scenery.Valid U := by
  obtain ⟨_, _, _, a⟩ := s
  exact a.scenery

theorem finalMarker : FinalMarker U m.kit Y (m.mark Y) := by
  obtain ⟨_, _, _, a⟩ := s
  exact a.decks.finalMarker

theorem final {t} (mast : Mast x U m Y t) : t.Final (m.station U Y) :=
  ⟨mast.normal, fun _ a sp => by
    unfold Stamp.text
    rw [mast.mark]
    exact s.finalMarker.later _ sp a.valid⟩

theorem fits {w a y mark b}
    (swell : Swell (x.machine m) (m.station U Y) w a y mark b) :
    (plank U (x.lamp m)).ok (glow (x.lamp m) a) := by
  refine swell.crest_fits rfl s.aboard.toFoundation ?_
  obtain ⟨_, _, _, ag⟩ := s
  exact fun i => (ag.lamp i).scale

theorem stack_wave {D : Type} [AddCommGroup D] {t} (mast : Mast x U m Y t)
    {v} (g : (yard x U m Y).Grown v)
    {q : Sheet _ D} (pq : ParcelTest x U m Y q)
    (pos : Y.White (v.width + q.tag.width)) :
    Wave x U m Y (stack t.batch v.box q.box) (v.width + q.tag.width) (v.year + q.tag.year)
      (rank _ U v.box * rank _ U q.box) := by
  have w := (s.final mast).stack_swell (g.parcel 0) pq s.scenery.roles_disjoint pos
  rw [mast.mark] at w
  exact w

end Staffed

theorem Wave.stays {a w y b} (s : Wave x U m X a w y b) :
    a.Stays U X.slots :=
  s.marked.toClear.stays

namespace Estate
variable (e : Estate x U m X Y Z)
include e

theorem loaded {a w y b} (s : Wave x U m X a w y b)
    {v} (g : (yard x U m Y).Grown v) :
    (yard x U m Y).Grown (load a v) :=
  Swell.load_grown s rfl e.left.aboard.toFoundation rfl g

theorem merge (d : Bool) {a w y b p l t c}
    (s : Wave x U m X a w y b)
    (q : Wave x U m Y p l t c) :
    Wave x U m Z (joint d a p) (w + l) (y + t) (b * c) :=
  (e.graft.sync m U).joint_swell d s q

end Estate


theorem Staffed.exists_vol [Serre.Available.{0}] (s : Staffed x U m Y) :
    ∃ vol, Continuous vol ∧ Worthy (m.station U Y) (x.lamp m) vol := by
  obtain ⟨_, _, _, ag⟩ := s
  obtain ⟨v, pos⟩ := ag.bright
  refine ⟨fun w => v fun i => (w i : ℝ), pos.continuous.comp (continuous_pi fun i =>
    Rat.continuous_coe_real.comp (continuous_apply _)), ?_, ?_⟩
  · exact (Staffed.fits ⟨_, _, _, ag⟩)
  · intro w a y m' c h
    have hp := h.crest rfl pos
    have fit := Staffed.fits ⟨_, _, _, ag⟩ h
    change len _ ((plank U _).totalObj (glow _ _)) = _
    rw [ULPlan.totalObj_eq _ _ fit]
    apply tendsto_nhds_unique (U.ranked_transfers _ _)
    refine hp.congr' (.of_forall fun i => ?_)
    refine Eq.trans (one_mul _).symm ?_
    rw [← (ag.lamp i).scale]
    exact ((x.lamp m i).eye.len_eval _).symm

end Hold

end OAI.NumberTheory.Langlands.LatticeModifications
