module

public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Passenger
public import OAI.NumberTheory.Langlands.LatticeModifications.Airspace.Dial
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Vital
public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Rotation
import OAI.NumberTheory.Langlands.LatticeModifications.ProvincePaint

/-! # A passenger reading joint stickers -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Worth

open Filter _root_.Topology Set Custodian PIT Supply
variable {F : Type} [Field F] [NumberField F] [GenericKit.{0}] [VelocityKit.{0}]
  [Serre.Available.{0}]
  {K : LabelKit} {R : RateAtlas K} {q : Nat.Primes}
  {S : FieldSetup F} {l : S.Scope q} {y : ℕ → S.QuakeShape}
  {s : Spire l}
  {I : Type} {M : Machine I} {p : Lamps M} {h : Holders p} {b : Books h.gears}
  {r : PIT.Station I} {D : Deck r.U} {z : Booklet h b s.Pair}
  {H : Fleet R q} {t : Terrain l y} {P : Parade H t b}
  {i : I} {A : Badges}

omit [Serre.Available] in
lemma Parade.Display.layout [Campaign.HaveLayout] (d : P.Display r D z) :
    ∃ L : Campaign.Layout l y s.slots, L.At t.venue.tariff t.venue := by
  obtain ⟨_,day⟩ := d.ready.days.exists
  exact Campaign.HaveLayout.make _ _ _ (fun k hk => day.fits.legal.legal k
    (Finset.image_subset_image d.prints.sub (show k ∈ r.F.slots from d.prints.slots.symm ▸ hk)))

namespace Passenger

open Wall

variable (x : Passenger P r D z i A)
  {a : Airspace s} (ha : a.Valid)

include ha in
lemma axis : Swivel x.bus.r A a :=
  ⟨ha,x.showDay.stays,x.listed.slots⟩

lemma stays (j) : s.Stays (x.bus.r.v j) := x.showDay.stays

lemma pair (j) (u) : (x.axis ha).pair (x.stays j) u = x.site j u := rfl

lemma sigma : x.bus.r.s0.sigma A = 1 := t.sigma A

lemma total {Ω : Mask S} {e : Eagle s Ω} {paint : Paint S r}
    (u : Turn t r.F e paint) (j : ℝ) :
    ClockData.PeakWidth.total (paint (r.here A.width, j)) =
      S.clock.bleed (x.bus.r.s0.dab x.bus.r.x ⊤ A) := by
  rw [u.total]
  apply congrArg
  exact (t.sched.paint_width x.paying.face).trans (t.sched.dab_chip_top A).symm

lemma station : x.bus.r.Valid x.bus.U A := x.bus.station.mono x.listed.sub

include ha in
lemma office (vit : H.Vital.{0} l)
    {L : Campaign.Layout l y s.slots} (lim : L.At t.venue.tariff t.venue) :
    a.Office x.bus.r A x.bus.v x.shelfFace L where
  axis := x.axis ha
  slots := x.listed.slots
  active := lim.active (x.listed.slots ▸ x.station.v)
  rich := x.shelf.rich
  hot :=
    letI : x.bus.U.CI := x.today.ci
    (vit _ (fun i => (x.bus.q i).vox) (fun i => (x.bus.member i).has)
      _ _ x.station x.valid).1 tendsto_const_nhds

variable {Ω : Set (Offset S.n F)} {hΩ : Ω.Nonempty} {B : Dome (l.imprint hΩ) a.fan}
  {k : Mask S} {n : ℕ} {j : ℝ} {d : B.Fees} {f : s.Pair → ℝ}
  [Roofs] (hk : ↑k ⊆ Ω)
  (b : a.Bright B n j d) (ink : a.Inks B n d f)

include hk b ink

lemma bid :
    ((x.axis b.valid).roll Ω k).bid x.shelfFace (a.post B n j d) =
      x.roof (a.reading n k j f) :=
  b.bid ink hk _ x.stays x.shelf.rich

end Passenger
end OAI.NumberTheory.Langlands.LatticeModifications.Worth
