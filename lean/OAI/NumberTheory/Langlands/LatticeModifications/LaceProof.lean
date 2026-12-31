module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Lace
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Payor
import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Nominal
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.QuietBook
import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.FromInk

/-! # Earning silence -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue

open _root_.Filter _root_.CategoryTheory

lemma silent_of_entry {I : Type} {U : UFrame I} {ι : Type} [Finite ι] {L : Lab ι}
    [BookLaw]
    {A : Venue L} {B : I → Venue L} {d}
    {f : A.C ⟶ (Catalog.family U B).book.C} {r u}
    (a : A.Staffed) (b : (Catalog.family U B).Stock d)
    (p : A.Passport (Catalog.family U B).book (.id _) r f)
    (h : ∀ᶠ i in U.f, (B i).P.Silent u) :
    A.P.Silent u := by
  have hm := b.inPrint.silent tendsto_const_nhds (v := u) (h.mono fun _ t _ => t)
  exact Chart.Quiet.pull (p := .id ι) hm a.bench b.inPrint.bench p.safe
    (fun _ hz => p.quotes (L.tube_subset_ctube hz))

end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open ArithmeticIntersections Arith Supply Emission Rush _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab _root_.Filter
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [VelocityKit.{0}]
  {W : Palace S}

variable [Serre.Available.{0}] [W.Installed] [Payroll W]
  [BookLaw]
  {D : Daylight S} {r : Wall.Reservoir} {c : Census}

lemma WidthPayor.subdued {P : Pulp W} {g : Rise P.l Unit} {z : g.Tags} {d : Diadem g}
    {k : Crown d} {G : Face} {j : ℕ}
    (pay : WidthPayor W D r c) (E : P.Brief z G j k c)
    (mode) {H} (h : 1 ≤ H) {e : Deck frame} {m}
    (act : P.ActDeck G e m (fun _ => H)) :
    P.Subdued z G d (((P.film P.pol).years (fun _ => H)).venue frame mode G m) := by
  have b := pay.issued E h act
  have v := (b.lights mode).staffed
  exact ⟨v,fun X => ((b.sends X trivial).valid mode).silent v _⟩

theorem WidthPayor.lace [Reamp.{0}] [Desk W] [Theme.GrowLaw] [CableKit] [BareLaw]
    (pay : WidthPayor W D r c) : Lace W c := by
  constructor
  · intro _ _ _ _ _ _ _ E; exact pay.subdued E
  · intro P _ _ _ _ _ _ E mode _ _ _ V b w far i fit
    have shot := (E.viable.duty.finale far).shot E.ne fit
    have src := shot.ink_src (bareLaw _ mode)
    refine ⟨src,fun X u h => Venue.silent_of_entry src (shot.choir.stock (bareLaw ..))
      (shot.direct_passport (bareLaw ..)) ?_⟩
    exact far.lim.eventually ((eventually_ge_atTop (1:ℝ)).mono fun _ hH =>
      (pay.subdued E mode hH (E.viable.duty.actDeck_terminal E.sub E.ne hH)).silent X h)

end OAI.NumberTheory.Langlands.LatticeModifications.Solo
