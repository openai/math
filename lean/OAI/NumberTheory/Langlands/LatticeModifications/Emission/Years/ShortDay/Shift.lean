module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Angle
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.ShortDay.Wheel

/-!
# Sliding out of the singleton (compare `Angle`)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply PIT _root_.Filter

namespace Emission.Years.ShortDay

open _root_.CategoryTheory Probe

variable [Serre.Available.{0}]
variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
variable {x : Years K T} {U : UFrame I} {p : x.Buttons} {s : ℕ → ℕ}
variable {c : Card U} {d : Deck U} {F : Face} {m n : T.Records} {r : ℝ}
variable (a : x.ShortDay U p s {c} F m) (b : x.ShortDay U p s d F n)
variable (h : Theme.Records.Augment U F m F n r)
include a b h

theorem includes : (x.stage U).Includes F m F n :=
  h.includes a.stocks a.sound b.sound _ _

theorem link [Forge.DialLaw]
    {cap : ℕ} (k : ((x.stage U).bill F m).Stocked cap) :
    Nonempty (TillLink ((x.stage U).bill F m) ((x.stage U).bill F n)
      ((a.includes b h).seeds F.plainHead.eff) F.cone (F.route F) r) := by
  have tester : (Forge.fence (x.wharf m U F)).Includes
      (M := x.machine m) (R := (x.machine n).R) (Forge.fence (x.wharf n U F)) :=
    h.includes a.stocks a.sound b.sound _ _
  let z := x.wheel p s m F F
  have v : z.Ready U F := a.age.ready fun _ => id
  have shifted : (z.shift n).Ready U F := by
    refine b.wheel (Face.daylot_ok fun _ => id) ?_ ?_ v.disj
    · intro j
      have paint : (x.axes p s m F j).Paints (x.wharf m U F) (x.wharf n U F)
          (Forge.pastels _ _) (colors x p m _ n j) := by
        refine Forge.Prints.paints ?_ tester fun _ => h.slots
        filter_upwards [a.stocks,a.sound,b.sound,h.enlarges] with i st old new inc
        intro _ _ _ chip
        exact st.replicate _ _ old new inc _ chip.legal
      exact paint.ready (v.deploy j).toReady
    · intro j
      exact (a.one.and (v.deploy j).usage.valid).mono fun _ g => g.1.mono g.2
  have sl : Slider (M := x.machine m) (R := (x.machine n).R)
      ((x.stage U).bill F m) ((x.stage U).bill F n) (.id _)
      ((a.includes b h).seeds F.plainHead.eff)
      (x.anchor p s F m) (x.mate p (F.daylot s) F m n) :=
    ⟨Playbill.skid (M := x.machine m) (R := (x.machine n).R)
      (C := (x.stage U).bill F n) (.id _) k.toSetup (a.includes b h).slated (.id _) (fun _ => rfl),
      rfl, Forge.DialLaw.twin v a.basic (colors x p m _ n) tester.covers, fun _ => rfl⟩
  have ak := a.age.anchor.loaded k.toSetup
  have mate := sl.placed ak rfl (h.kit b.sound) (inv_pos.mpr h.pos) (h.scaled a.age b.sound)
  refine ⟨TillLink.pane a.age.anchor ⟨mate,b.calibrated shifted⟩ k rfl ?_⟩
  have q := sl.view ak (x.viewer m) (F.plain_live F h.face h.slots)
  refine Eq.mp (congrArg _ (show 1 / r⁻¹ = r by simp)) ?_
  exact Roll.Faired.identical q

end Emission.Years.ShortDay
end OAI.NumberTheory.Langlands.LatticeModifications
