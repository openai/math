module
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Fresh
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit.Fits.Gift
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Skit
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Kiosk.Drum
public import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Crescent
public import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Prism

/-!
# Playing a Skit

Apply chamber kernels to the actual-year Stage, matching representatives
definitionally; calibration yields both possession of kiosk permissions
and a specific award payroll. Assumes Crescent on coverage.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Lander Author Mandate PIT Cache Peak BoxOffice
open scoped Ac
open Supply Rees

class SkitSpectrum : Prop where
  release {I D K ι : Type} {M : Machine I} [Serre.Available.{0}] [AddCommGroup D]
    {b : Spectrum M D} {s : K → M.Pick} {e : Edict M D ι} :
    b.Laws s e → 0 ≤ e.st.pad → e.head.Valid e.st.F →
    (b.lease s e.st).Valid e ∧
    (b.lease s e.st).Reads (b.reader e.st.U) e.st e.head ∧
    (b.reader e.st.U).Checks e

namespace Persona.Show

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D}
  {b : Album x U}
  {a : Persona b y}
  [Serre.Available.{0}]

structure Cue (d : a.Show) (h : Perch b.run.years U a.site.X a.site.Y a.m)
    (μ : ℝ) (r : Budget) (δ : ℝ) (B : Board) : Prop where
  active : a.year.Active B.c B.g
  accept : d.Accepted B μ r δ
  valid : h.Valid U
  apart : h.toConfig.Apart U

namespace Cue

variable {μ : ℝ} {r : Budget} {δ : ℝ} {B : Board}
  {d : a.Show} {h : Perch b.run.years U a.site.X a.site.Y a.m}
  (z : d.Cue h μ r δ B)
include z

lemma staff : h.Staff := h.staff z.valid z.apart

lemma role : h.crew.Valid U :=
  let u := z.staff
  ⟨u.x,u.y,u.peak,u.x_inside,u.y_inside⟩

lemma wages : d.j.Wages a.cab B.c h.crew :=
  z.active.prelude.wages d.j z.accept.valid _ z.role

lemma fits : (d.duo h).Fits :=
  Jubilee.fits z.wages.route z.accept.site z.accept.good z.accept.full z.role

lemma links : (d.duo h).Links (d.envelope h).bids :=
  ⟨z.wages.pilot.linked_x,z.wages.pilot.linked_y⟩

lemma vol : 0 < d.volume :=
  mul_pos (S.clock.kappa_pos _ z.accept.site.sane.native.pos) z.accept.valid.pos

lemma fundedX : (d.j.port a.cab h.crew).Funded S.clock.totalDim :=
  ⟨z.wages.chest.rich false d.j.X _ z.role.x, z.wages.chest.fullBond false d.j.X _ z.role.x⟩

lemma fundedY : (d.j.starboard a.cab h.crew).Funded S.clock.totalDim :=
  ⟨z.wages.chest.rich true d.j.Y _ z.role.y, z.wages.chest.fullBond true d.j.Y _ z.role.y⟩

lemma funded : (d.j.arena a.cab h.crew.z).Funded (d.envelope h).bids (2*S.clock.totalDim) :=
  let ⟨_,sold⟩ := z.wages.pilot.sales
  let e := z.wages.pilot.engine sold
  ⟨e.rich,e.bond⟩

lemma prize [Probe.PricingAPI] [WalletLaw] :
    (d.award h μ r δ).Ready (d.duo h) ∧ Guaranteed z.links (d.award h μ r δ) := by
  have t : 0 < S.clock.totalDim := by
    have := z.accept.site.panels
    exact Finset.sum_pos (fun i _ => z.accept.site.dim i) Finset.univ_nonempty
  exact WalletLaw.purse z.links z.fits z.fundedX z.fundedY z.funded
    t (by omega) z.vol z.accept.festival

lemma validAt : h.ValidAt b.run.buttons (fun _ => S.clock.totalDim) :=
  ⟨z.valid,
    ⟨_,z.active.age ⟨_,a.site.i.2⟩ a.site.left⟩,
    ⟨_,z.active.age ⟨_,a.site.j.2⟩ a.site.right⟩⟩

lemma grant : a.year.Grant d.j.H :=
  z.active.grant d.j.H z.accept.valid.head

lemma port : Teller.Deposit.Fits (x := h.ex) (p := b.run.wide) (m := a.m)
    d.depX b.run.buttons (fun _ => S.clock.totalDim) :=
  { z.grant.fits false d.j.X _ z.validAt.fx rfl with age := z.validAt.gx }

lemma starboard : Teller.Deposit.Fits (x := h.ey) (p := b.run.wide) (m := a.m)
    d.depY b.run.buttons (fun _ => S.clock.totalDim) :=
  { z.grant.fits true d.j.Y _ z.validAt.fy rfl with age := z.validAt.gy }

lemma disjoint : Disjoint a.site.X.slots a.site.Y.slots := by
  rw [z.accept.site.left,z.accept.site.right]
  exact Finset.disjoint_singleton_left.mpr fun h =>
    z.accept.site.sane.diff (Finset.mem_singleton.mp h)

omit [Serre.Available] z in
lemma spot :
    h.Spot (d.j.port a.cab h.crew) (d.j.starboard a.cab h.crew)
      (d.j.arena a.cab h.crew.z) :=
  ⟨rfl,rfl,rfl,rfl⟩

variable {g : Aglet I}

lemma ready (m : h.Moon g) :
    (h.kiosk g).Ready (d.duo h) :=
  spot.ready z.disjoint z.staff z.validAt m z.fits

lemma both :
    (h.kiosk g).BothMarks (d.j.port a.cab h.crew) (d.j.starboard a.cab h.crew)
      (d.j.arena a.cab h.crew.z) (a.m.mark a.site.F) :=
  spot.marks z.disjoint ⟨_,z.active.toMatinee.joint⟩

lemma sibling (m : h.Moon g) :
    (h.kiosk g).Sibling (v := d.j.arena a.cab h.crew.z)
      ((h.kiosk g).markBoth (a.m.mark a.site.F)) :=
  (z.ready m).sibling rfl rfl z.both

lemma clear {sat : ℚ} (hy : g.width = sat • a.site.Y.extend d.j.L.hy) :
    Tiny.ClearCase (h.kiosk g) (d.j.port a.cab h.crew) (d.j.starboard a.cab h.crew)
      ((h.kiosk g).markBoth (a.m.mark a.site.F)) sat :=
  let t := z.both (g := g)
  ⟨hy, h.satellite_rank g, t.left,t.right⟩

lemma credit [SkitSpectrum] [KrillLaw] :
    (h.kiosk g).Credit (x := d.j.port a.cab h.crew) (y := d.j.starboard a.cab h.crew)
      (d.envelope h).bids (Tiny.passage (d.envelope h)) (d.envelope h).reader := by
  obtain ⟨_,t⟩ := z.wages.pilot.sales
  have e := z.wages.pilot.engine t
  obtain ⟨v,r,c⟩ := SkitSpectrum.release e.polish le_rfl e.bond.basic.heading
  exact Kiosk.credit z.fundedX.bond.basic z.fundedX.rich.toGood
    z.fundedY.bond.basic z.fundedY.rich.toGood
    e.bond.basic e.rises ⟨_,e.rich⟩ v r c e.polish z.port.filteredBy

variable [Probe.PricingAPI] [SkitSpectrum] [KrillLaw] [WalletLaw]
  [Tiny.Prism] [Tiny.Kit] [MintLaw] [KioskLaw]

lemma play (crescent : (Iris.broadcast S B.c).Coverage → Tiny.Crescent d.j a.cab h.crew) :
    d.Skit h μ r δ B where
  wages := z.wages
  validAt := z.validAt
  x := z.port
  y := z.starboard
  award := z.prize.1
  enrolled m :=
    Kiosk.enroll z.links (z.ready m) (z.sibling m) z.credit z.wages.radiance.valid
  payroll cov bal {g sat} m hy := by
    have moon := crescent cov z.staff.extra.has bal (d.award h μ r δ) rfl rfl
    have sun := Tiny.Prism.ready z.port (h.kiosk g) (z.ready m).left z.accept.good.pos_x
    exact Kiosk.activate z.links (z.ready m) (z.sibling m) (z.clear hy)
      z.credit z.wages.radiance.valid z.prize.1 z.prize.2 moon sun

end Cue
end Persona.Show
end OAI.NumberTheory.Langlands.LatticeModifications
