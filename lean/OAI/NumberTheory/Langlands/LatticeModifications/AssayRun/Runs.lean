module

public import OAI.NumberTheory.Langlands.LatticeModifications.AssayRun.LagVerdict
public import OAI.NumberTheory.Langlands.LatticeModifications.Quote
public import OAI.NumberTheory.Langlands.LatticeModifications.Terrain.Season
import OAI.NumberTheory.Langlands.LatticeModifications.AssayRun.Deck
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Deck.Under

/-!
# Trial reports
 - actual (as at a paid station)
 - mission through lag (rank)

A whole trial: for every positive word on a slot.
In actual trials we can view all terrain and measurements as
sitting on a single timeline (inner index possibly already through lag).
In mission trials we concern ourselves also with the reading **after**
the variable lag inside the speed limit.

Primitives here are stated without reference to the approval machinery.
Everything about the assays (including each likelihood or cost) should
be understandable for the purpose of authenticating a fixed positive word
at a fixed trial. Their actual unrolling in context follows separately.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.AssayRun

open Supply
open Filter _root_.Topology
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {B : Backdrop}
  [GenericKit.{0}] [VelocityKit.{0}]
  {I : Type} {o : Outpost B} {l : S.Scope o.p} {y : ℕ → S.QuakeShape}

open Tender

/-- All single-slot words in an actual trial. -/
structure ActualRun (o : Outpost B) {l : S.Scope o.p}
    (L : Loupe I) (f : Face) (T : I → Terrain l y) (t : Terrain l y)
    (x : I → (B.script S o.sys).Plan) : Prop where
  calibrated : L.Calibrated f
  climate : Terrain.Climate L.frame f T t
  fits : Terrain.Fits f t
  fits_during : ∀ᶠ i in L.f, Terrain.Fits f (T i)
  verdict (A : Badges) : A ⊆ L.pool → A.slots.card = 1 →
    Verdict (o := o) L f T t A (fun i => x i (L.letters A i))


lemma actualRun (income : o.Income l)
    {L : Loupe I} {f : Face} {T : I → Terrain l y} {t : Terrain l y}
    {x : I → (B.script S o.sys).Plan}
    (cal : L.Calibrated f)
    (climate : Terrain.Climate L.frame f T t) (fits : Terrain.Fits f t)
    (during : ∀ᶠ i in L.f, Terrain.Fits f (T i))
    (ex : L.Exam (agendas (actual o T)) x) :
    ActualRun o L f T t x := by
  refine ⟨cal,climate,fits,during,fun A a s => ofPrize income cal climate fits a s ?_⟩
  exact (Terrain.pass_iff o (climate.valid (cal.on a)) _).mp
    (pass_iff.mp (ex A a) s)

variable {X : I → WireSys B.N}

/-- All single-slot words, through lag. -/
structure LagRun (L : Loupe I) (f : Face) (r : Mission.Run X o l y) (t : Terrain l y)
    (x : ∀ i, (B.script S (X i)).Plan) : Prop where
  calibrated : L.Calibrated f
  climate : Terrain.Climate (r.during L.frame) f r.site t
  fits : Terrain.Fits f t
  fits_during : ∀ᶠ j in (r.during L.frame).f, Terrain.Fits f (r.site j)
  verdict (A : Badges) : A ⊆ L.pool → A.slots.card = 1 →
    LagVerdict L f r t A (fun i => x i (L.letters A i))

lemma lagRun (income : o.Income l)
    {L : Loupe I} {f : Face} {r : Mission.Run X o l y} {t : Terrain l y}
    {p : Purse S X} {x : ∀ i, (B.script S (X i)).Plan}
    (cal : L.Calibrated f)
    (climate : Terrain.Climate (r.during L.frame) f r.site t)
    (fits : Terrain.Fits f t)
    (during : ∀ᶠ j in (r.during L.frame).f, Terrain.Fits f (r.site j))
    (ex : L.Exam (agendas p) x)
    (works : r.Works L.frame) (go : Refines p (hike r) L.frame f) :
    LagRun L f r t x := by
  refine ⟨cal,climate,fits,during,
    fun A a s => ofWins income cal works climate fits a s ?_⟩
  have on := cal.on a
  apply ((works.live climate on).pass_iff _).mp
  exact go _ _ ⟨on,s⟩ _ (pass_iff.mp (ex A a) s)

end OAI.NumberTheory.Langlands.LatticeModifications.AssayRun

/-!
## Verdicts on an actual deck
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.AssayRun

open Supply
open Filter _root_.Topology
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {B : Backdrop}
  [GenericKit.{0}] [VelocityKit.{0}]
  {I : Type} {o : Outpost B} {l : S.Scope o.p} {y : ℕ → S.QuakeShape}

open Tender
variable {U : UFrame I}

lemma actualDeck (income : o.Income l) {d : Deck U} {f : Face}
    {T : I → Terrain l y} {x : I → (B.script S o.sys).Plan}
    (hd : d.Under f)
    (winter : Terrain.Season.In f T d.epoch)
    (ok : Agenda.OK (agendas (actual o T)) d x) :
    ∀ᶠ i in U.f, ∃ t, ActualRun o (design d i) f T t x := by
  filter_upwards [calibrated hd, winter, exam hd.valid hd.nonempty ok]
    with i cal season ex
  obtain ⟨t,tf,cl⟩ := season.limit
  exact ⟨t,actualRun income cal cl tf season.fits ex⟩

end OAI.NumberTheory.Langlands.LatticeModifications.AssayRun
