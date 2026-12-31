module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.LibrationRise
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Stage
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Orbit
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.AgeFacts
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Compensation

/-!
Year seeds; iso orbit under gliding vacua, exact-width representatives.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply PIT _root_.CategoryTheory Emission
open scoped Ac

namespace Emission.Years

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable {x : Years K T} {U : UFrame I} {p : x.Buttons}
variable {d : Deck U} {s : ℕ → ℕ} {F : Face} {m : T.Records}

local notation "H" => Theme.Show.hedge (x.stage U) m F
local notation "rango" => PIT.rank (x.machine m) U

def Snapping (x : Years K T) (U : UFrame I) (F : Face) (m : T.Records) (mode : Seal.Mode) : Prop :=
  let G' := ((x.stage U).hedge m F).grove
  ∀ {v w : G'.V} (e : G'.edge v w) {r},
    v.val.width = w.val.width →
    PIT.rank (x.machine m) U v.val.box = PIT.rank (x.machine m) U w.val.box →
    e.shoot.Rises U r →
    ∀ y, IsIso (((x.scene U F m).gen mode).map (.horizontal e y))

variable (h : x.Age U p s d F m)
include h

theorem Age.snap (v : (H).grove.V) :
    ∃ w : (H).grove.V, w.val.width = v.val.width ∧ w.val.aux = v.val.aux ∧
      ∀ᶠ i in U.f, w.val.year i = v.val.width := by
  have a := v.property
  obtain ⟨_, l⟩ := h.aboard.stock.has_heading
  obtain ⟨Y, rY, per⟩ := l.leading.refill h.scenery.rolesSeed.has
    a.usage.spare.batchSpare a.usage.valid (.const l.1 a.width.supports)
  exact ⟨⟨{ v.val with w := Y }, rY,
    (Approaches.const a.width.supports).congr (per.mono fun _ i => i.2.2.symm),
    a.bound⟩, rfl, rfl, per.mono fun _ i => i.2.2⟩

theorem Snapping.orbit {mode : Seal.Mode} (sn : x.Snapping U F m mode)
    (v w : (H).grove.V) (eqw : v.val.width = w.val.width)
    (eqr : rango v.val.box = rango w.val.box) (y) :
    let gen := (x.scene U F m).gen mode
    Nonempty (gen.obj (v, y) ≅ gen.obj (w, y)) := by
  let N g := (H).Grown g ∧ g.width = v.val.width ∧ rango g.box = rango v.val.box
  have walk : Libration U (H).region id N v.val w.val :=
    Hedge.librate («H» := H) h.aboard.stock h.scenery.rolesSeed.has
      h.aboard.toFoundation.wealth h.scenery.regionSeed
      ⟨v.property, rfl, rfl⟩ ⟨w.property, eqw.symm, eqr.symm⟩
  intro gen
  suffices ∀ {a b}, Libration U (H).region id N a b → ∀ ha hb,
      Nonempty (gen.obj (⟨a, ha⟩, y) ≅ gen.obj (⟨b, hb⟩, y)) from this walk _ _
  intro _ _ go
  induction go with
  | refl => exact fun _ _ => ⟨Iso.refl _⟩
  | step ha hb f rise =>
      have legal : (H).Legal f := rise.legal rfl (Eventually.of_forall fun _ ↦ le_rfl)
      have iso := sn (v := ⟨_, ha.1⟩) (w := ⟨_, hb.1⟩) ⟨f, legal⟩
        (ha.2.1.trans hb.2.1.symm) (ha.2.2.trans hb.2.2.symm) rise y
      intro _ _
      exact ⟨@asIso _ _ _ _ _ iso⟩
  | symm _ ih => exact fun ha hb => (ih hb ha).map Iso.symm
  | trans p _ i j =>
      intro ha hb
      obtain ⟨e⟩ := i ha p.ends.2.1
      exact (j p.ends.2.1 hb).map (e ≪≫ ·)

theorem Snapping.aux {mode : Seal.Mode} (sn : x.Snapping U F m mode)
    (v w : (H).grove.V) (eqw : v.val.width = w.val.width)
    (eqa : v.val.aux = w.val.aux) (y) :
    let gen := (x.scene U F m).gen mode
    Nonempty (gen.obj (v, y) ≅ gen.obj (w, y)) :=
  sn.orbit h v w eqw
    (congrArg (fun A => rango (Grain.byWire A).box) eqa) y

end Emission.Years

class SnapLaw : Prop where
  snapping {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
    {x : Years K T} {U : UFrame I} {p : x.Buttons}
    {d : Deck U} {s : ℕ → ℕ} {F : Face} {m : T.Records} :
    x.Age U p s d F m → ∀ mode, x.Snapping U F m mode

end OAI.NumberTheory.Langlands.LatticeModifications
