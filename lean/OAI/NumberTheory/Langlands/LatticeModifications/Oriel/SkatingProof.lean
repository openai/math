module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Mane
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Skating
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw

/-! # Paired fee skate through a horizontal augment -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open DG Lab _root_.Filter Supply PIT Emission XP
open scoped Ac Topology

set_option backward.isDefEq.lazyProjDelta false


open Probe

private lemma follows (F G : Face) (u) :
    (F.window G).route u = F.route G ((F.window F).route u) := by
  rw [Face.window_route,Face.window_route,Face.route_self]
  rfl

private lemma soft (F G : Face) : ∃ u, (F.window G).Soft G.cone u := by
  have hu : (fun _ : F => Complex.I) ∈ F.cone.tube := fun i => zero_lt_one
  exact ⟨_, (Stencil.soft hu ((window_enters F).maps hu)).map (F.safe_route G) (follows F G)⟩

theorem skatingProof [DayLaw] [Forge.DialLaw] [Service] : Skating where
  skate { _ I K _ T x U F G m n b s t a D } age hb r aug j := by
    have late := hb.choose_spec.age
    have setup := age.polished.toProduction.toSetup
    obtain ⟨z,ready,w⟩ := hb.fuse_shift age aug (Face.daylot_ok le_rfl)
    let y := z.shift n
    let X := Abacus.mk (x.scenery.stamp m F) z.ruler
    let Y : Abacus (x.machine n) Idle _ :=
      ⟨(x.scenery.stamp m F).transfer (x.machine n).R, y.ruler⟩
    have slide : Slider (M := x.machine m) (R := (x.machine n).R)
        (bare x U F m) (bare x U G n) (.id _) (j.seeds _) X Y :=
      ⟨Playbill.skid _ setup j.slated _ (fun _ => rfl),rfl,
        age.twin late aug ready, fun _ => rfl⟩


    have v := ready.valid age age.atMark
    have pl := slide.placed ⟨setup,v.calibrated.toRuns,_,v.toPlaced⟩
      rfl j.kit (inv_pos.mpr aug.pos) (aug.scaled age late.sound)
    exact ⟨F,inferInstance,_,⟨{
      st := F.window F
      enters := window_enters F
      covers := F.window_covers
      high := by rw [window_label]; exact tendsto_id
      ruler := z.ruler
      cal := v.calibrated
      ep := {
        ab := Y
        s := F.window G
        tag := (harness y).tag
        width := harness_width y
        zero := harness_zero y
        s' := costencil G (F.daylot s)
        route := mane (F.daylot s) G
        cal := w.calibrated hb
        scale := _
        place := pl }
      route := follows F G
      soft := soft F G
      slide := slide
      place := ⟨_, v.toPlaced⟩
      persists := fun _ h => ⟨h.supports.mono aug.face,h.nonneg, by rw [← aug.slots]; exact h.positive⟩
    }⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
