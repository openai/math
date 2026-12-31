module

public import OAI.NumberTheory.Langlands.LatticeModifications.AssayRun.Verdict
public import OAI.NumberTheory.Langlands.LatticeModifications.Terrain.Season
public import OAI.NumberTheory.Langlands.LatticeModifications.Quote
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Deck.Under
import OAI.NumberTheory.Langlands.LatticeModifications.AssayRun.Deck
import OAI.NumberTheory.Langlands.LatticeModifications.AssayRun.Runs

/-!
Inspect actual positive words at a loupe.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.AssayRun

open LatticeModifications Supply
open Filter _root_.Topology
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {B : Backdrop}
  [GenericKit.{0}] [VelocityKit.{0}]
  {I : Type} {o : Outpost B} {l : S.Scope o.p} {y : ℕ → S.QuakeShape}

/-- Full inspection at a loupe. Almost all seasons in Deck give this.
Positive words can be tested at any limiting terrain at this loupe. -/
structure Inspected (o : Outpost B) {l : S.Scope o.p}
    (L : Loupe I) (f : Face) (T : I → Terrain l y)
    (p : I → (B.script S o.sys).Plan) : Prop where
  calibrated : L.Calibrated f
  season : Terrain.Season L.frame f T
  verdict (t : Terrain l y) :
    Terrain.Fits f t → Terrain.Climate L.frame f T t →
      ∀ A : Badges, A ⊆ L.pool → A.Nonempty →
        Verdict (o := o) L f T t A (fun i => p i (L.letters A i))

open Tender

variable {U : UFrame I}
lemma unary (income : o.Income l) {d : Deck U} {f : Face} (one : f.slots.card = 1)
    {T : I → Terrain l y} {p : I → (B.script S o.sys).Plan}
    (hd : d.Under f) (ok : Agenda.OK (agendas (actual o T)) d p)
    (winter : Terrain.Season.In f T d.epoch) :
    ∀ᶠ i in U.f, Inspected o (design d i) f T p := by

  filter_upwards [winter, calibrated hd, exam hd.valid hd.nonempty ok] with i q c e
  refine ⟨c,q,?_⟩
  intro t ft cl A s ne
  apply (actualRun income c cl ft q.fits e).verdict A s
  have ca : A.slots ⊆ f.slots := by
    intro k hk
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_image_of_mem _ (c.sub (Finset.mem_image_of_mem _ (s ha)))
  exact le_antisymm (one ▸ Finset.card_le_card ca)
    (Finset.card_pos.mpr (Finset.image_nonempty.mpr ne))

end OAI.NumberTheory.Langlands.LatticeModifications.AssayRun
