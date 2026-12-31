module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Still.Engaged.Engagement
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Gates
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Paid
public import OAI.NumberTheory.Langlands.LatticeModifications.Fissure.Stock
public import OAI.NumberTheory.Langlands.LatticeModifications.ChartKit
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Advance
import OAI.NumberTheory.Langlands.LatticeModifications.Two
import OAI.NumberTheory.Langlands.LatticeModifications.SlotSplit
import OAI.NumberTheory.Langlands.LatticeModifications.BookMap

/-!
# Arrival

Wheel era and pairing laws at an engagement.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ministry

open CategoryTheory.Langlands

open Filter Supply Costume Emission Lander Custodian
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {t : Terrain l y}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {σ : Script} {P : Plate l E σ}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D}
  {s : Spire l} {Ω : Worth.Mask S} {e : Eagle s Ω}

variable [LocalCore C] [SemTensor C] [TailTensor C]

namespace Still

variable {a : Still x U t} {H : Fleet R p} {Pch : Legend.Patch l}
  {dim : Finset ℕ → ℝ → ℝ}
  {v : s.Stays t.venue} {f g : Face}
  {lit : a.shot.run.Lit} {k : PIT.Dials I}

namespace Engaged
variable (j : a.Engaged H Pch dim e f g)
include j

lemma season : Terrain.Season U f a.shot.T :=
  ⟨.of_forall fun _ => j.fits,t,j.fits,j.fits.legal.climate (.of_forall fun _ => rfl)⟩

lemma episodes : ∀ᶠ i in U.f, a.shot.Episode H Pch dim f i t :=
  j.wages.episodes.mono fun _ hi =>
    hi t ⟨j.fits.legal.climate (.of_forall fun _ => rfl),j.fits⟩

lemma smaller {g' : Face} (ne : g'.Nonempty) (sub : g' ⊆ g) :
    a.shot.run.years.Age U a.shot.run.buttons (fun _ => (H.ore S).d) a.d g' a.m :=
  (j.warm.hearth (e := a.shot.run.d) j.season (.of_forall fun _ => j.width)).lights
    j.booked.under j.booked.winter j.booked.ok ne (fun c hc => sub.trans (j.covers c hc))

lemma wingSlots (d) : (g.onSlots {s.slot d}).slots = {s.slot d} :=
  wing_slots (r := a.shot.station g) j.slots d

lemma wingNE (d) : (g.onSlots {s.slot d}).Nonempty :=
  wing_nonempty (r := a.shot.station g) j.slots d

lemma nonempty : g.Nonempty :=
  (j.wingNE false).mono (g.onSlots_subset _)

lemma age :
    a.shot.run.years.Age U a.shot.run.buttons (fun _ => (H.ore S).d) a.d g a.m :=
  j.smaller j.nonempty (Finset.Subset.refl _)

lemma aboard (k' : Gates (a.wheel g k)) :
    PIT.Aboard (a.wheel g k) a.shot.lamps :=
  let b := j.wages.ground.aboard j.age
  b.dial k (k'.adjusted b.stock)

lemma wing_aboard (k' : Gates (a.wheel g k)) (d) :
    PIT.Aboard (wing (a.wheel g k) s d) a.shot.lamps :=
  let b := j.wages.ground.aboard (j.smaller (j.wingNE d) (g.onSlots_subset _))
  b.dial k ((k'.wing_gates (s := s) d).adjusted b.stock)

lemma basic : (a.floor H v e lit g k).Basic where
  eagle := j.eagle
  printing := (j.wages.printing g).dial k
  imprint := (j.wages.imprint₀ j.nonempty j.sub
    (show a.shot.Stores H g.slots (a.both H v) from by rw [j.slots]; apply stores)).dial k
  good d := by
    rw [unary]
    exact (j.wages.good (Shooting.palette_of_fixed j.fits (.of_forall fun _ => rfl)
      (j.wingNE d) ((g.onSlots_subset _).trans j.sub) (j.wingSlots d).symm (j.patch d))).dial k
  deep := j.wages.deep

variable [Dust.ChartKit]

lemma coupled (k' : Gates (a.wheel g k)) :
    Floor.Coupled s (a.wheel g k) a.shot.h :=
  fun d => j.wages.two j.booked j.warm j.season k j.covers k'.slotted
    (bisects j.eagle.air.sane.diff j.slots d) (j.wingNE _) (j.wingNE _)

lemma stock (k' : Gates (a.wheel g k)) (Z) :
    Fissure.Stock (a.wheel g k) a.shot.lamps Z where
  aboard := j.aboard k'
  split := by
    filter_upwards [j.age.sound] with i hi A B h q
    have ok := j.warm.ready.valid _ hi
    have cat : CatWords A B (A ∪ B) := ⟨h.disjoint,rfl⟩
    apply ArrowEq.isIso ((Book.grade_spec
      (Dust.ChartKit.weaveBook hi.names ok.signed)).2.mul cat q)
    apply Tray.slotSplit hi.names ok.signed_sep cat q
    refine Finset.disjoint_left.mpr fun z za zb => ?_
    obtain ⟨_,m,rfl⟩ := Finset.mem_image.mp za
    obtain ⟨_,n,t⟩ := Finset.mem_image.mp zb
    exact h.passive _ n (t.symm ▸ h.active _ m)

end Engaged
end Still
end OAI.NumberTheory.Langlands.LatticeModifications.Ministry
