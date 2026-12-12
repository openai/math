module

public import OAI.NumberTheory.Transcendence.VolumeComparison.ThermalPrices.Stretch
import OAI.NumberTheory.Transcendence.Schanuel.VolumeComparison.Translations

/-!
# Stretch paired messages

Create a spread certificate by sending:
* the data of *all* modem legs westward
* and a hub index, in one message padded to modem dimension, eastward.
Or mirror both directions.

Thus a hub gain of twice the gap after recentering. See also
`Schanuel.VolumeComparison.Translations` for a similar idea in binary.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison

open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Tensor PeriodBounds PeriodBounds.ExactCosts

variable (M : PortLayout) (X : Type)

def onward (h g : ℝ) : Layout Plane (X × M.port) :=
  (berth M X (h+2*g)).map (· + -Side.east.hub g)

/-- Either side; generalization cf. SectorLimits.Fit. -/
theorem scene_spread [Fintype X] (hc : Fintype.card X ≤ Fintype.card M.port)
    (side : Side) (h : ℝ) {g : ℝ} (hg : 0 ≤ g) :
    Spread (M.scene (side.hub h) X)
      ((M.scene (side.hub (h+2*g)) X).map (· + -side.hub g)) g (Fintype.card M.port) := by
  classical
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le hc
  let A := M.bank
  let : Fintype A.supp := A.finite_supp.fintype
  let l : ExactCosts.Band (M.scene (side.hub h) X) (Fintype.card M.port) := {
    I := A.supp
    src := (↑)
    A := fun i => A.Leg i
    card := by
      rw [Fintype.card_congr (A.legEquivOn _ (Set.Subset.refl _)), Fintype.card_pi]
    msg := fun i x => A.coord i x.2
    reads := fun i _ _ e => A.at_coord _ _ _ e.2
  }
  let r : ExactCosts.Band (M.scene (side.hub h) X) (Fintype.card M.port) := {
    I := Unit
    src := fun _ => side.hub h
    A := fun _ => M.port
    card := by simp
    msg := fun _ x => j x.1
    reads := fun _ _ _ e => congrArg j (e.1 rfl)
  }
  refine ⟨side.hub g, l, r, ?_, ?_⟩
  · simpa [abs_of_nonneg hg] using side.dist_hub g 0
  intro s x y _ hl hr t e
  rw [PortLayout.scene_rel]
  constructor
  · rintro rfl
    refine j.injective (hr () ?_)
    rw [← e]
    change side.hub h + _ = _
    ext i
    fin_cases i <;> simp
    ring
  · by_contra ne
    exact ne ((A.coord_eq_iff ..).mp (hl ⟨t,_,_,ne⟩ e))

theorem berth_spread [Fintype X] (hc : Fintype.card X ≤ Fintype.card M.port)
    (h : ℝ) {g : ℝ} (hg : 0 ≤ g) :
    Spread (berth M X h) (onward M X h g) g (Fintype.card M.port) := by
  exact scene_spread M X hc .east h hg

theorem onward_log [Finite X] [Nonempty X] {F : Type} [Field F] (B : ConicProfile F)
    (h g : ℝ) (x) :
    B.log (onward M X h g) x = B.log (berth M X (h+2*g)) x := by
  exact OAI.NumberTheory.Transcendence.Schanuel.VolumeComparison.ice_translate B.conic _ _ _

end OAI.NumberTheory.Transcendence.VolumeComparison
