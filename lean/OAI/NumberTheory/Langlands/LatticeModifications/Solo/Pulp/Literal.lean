module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Deck

/-!
# Exact reading of ordinary data along identity-time trips
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp

open ArithmeticIntersections Arith Supply Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S}
variable {I : Type} {U : UFrame I} (P : Pulp W)

set_option backward.isDefEq.respectTransparency.types false in
/-- Eventually at every word on the Tray, the specialized ordinary
probe is *exactly* read over the donor's physical field. Still yearwise
data: this does not assert saturation on fixed words or at fixed degree. -/
theorem literal {d : Deck U} {m : (P.seat.script.theme I).Records}
    {n : (P.script.theme I).Records} (h : (P.cable (.id U)).Goes d m n) :
    ∀ᶠ i in U.f, ∀ w, w ⊆ (d.tray i).sigils → P.turn (m.plan i w) = n.plan i w := by
  filter_upwards [h] with i hi w hw
  have t : Tendsto (fun j => dist (P.turn (m.plan i w)) (n.plan j w)) (pure i) (𝓝 0) :=
    hi w hw
  simpa [Tendsto] using t

variable (m : (P.seat.script.theme I).Records)

/-- Projection preserving scale too, used at the single horizontal appointment. -/
abbrev project : (P.script.theme I).Records :=
  fun i => ⟨m.tray i, fun w => P.turn (m.plan i w), m.scale i⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma project_on (U : UFrame I) (i : I) (s) :
    ((P.cable (.id U)).line i).On s (m.plan i) (P.project m).plan := by
  intro w _
  change Tendsto (fun j => dist (P.turn (m.plan i w)) (P.turn (m.plan j w))) (pure i) (𝓝 0)
  simp [Tendsto]

lemma goes_project (d : Deck U) : (P.cable (.id U)).Goes d m (P.project m) :=
  Eventually.of_forall fun _ => P.project_on m U _ _

variable [VelocityKit.{0}]

abbrev realize : (P.script.theme I).Records :=
  fun i => ⟨m.tray i, (P.project m).plan i, (P.target I).scale i (m.tray i)⟩

lemma goes_realize (d : Deck U) : (P.cable (.id U)).Goes d m (P.realize m) :=
  P.goes_project m d

omit [HaveSun] [GenericKit] [Wires.ExtensionKit] [VelocityKit] in
private lemma id_step (U V : UFrame I) : (UFrame.Branch.id U).after V = V := by
  simp [UFrame.Branch.after, UFrame.Branch.id]
  rw [show V.ultra.bind pure = V.ultra from bind_pure _]

variable {P m} {g : Face} {d : Deck U}

/-- Exactly the projected horizontal Era passes the Actual Agenda checks. -/
lemma RankDeck.realize_ok (h : P.RankDeck g d m) (v : P.Viable) :
    (P.target I).OK d (P.realize m) where
  tray := h.ok.tray
  scale := by
    filter_upwards [h.ok.tray] with i hi t _
    change ((P.target I).scale i (m.tray i)).factor t = _
    rw [hi]
  on := by
    filter_upwards [h.ok.on] with i hi
    apply (Ordinary.role_iff ..).mpr
    replace hi := (Ordinary.role_iff ..).mp hi
    intro w hw
    exact (Ordinary.emb_tie _ P.turn w (m.plan i w) (m.plan i)).symm.trans
      (congrArg _ (show _ = m.plan i w from hi w hw))
  checks e he ne := by
    filter_upwards [v.passage (.id U) h.under e he ne, h.ok.checks e he ne] with i sends checks
    have := sends m (P.realize m) (Eventually.of_forall fun _ => P.project_on m U _ _) checks
    rwa [id_step] at this

lemma RankDeck.realize (h : P.RankDeck g d m) (v : P.Viable) {w : I → ℝ}
    (hw : ∀ᶠ i in U.f, 1 ≤ w i) :
    P.ActDeck g d (P.realize m) w :=
  ⟨h.toOnDeck, h.realize_ok v, hw⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp
