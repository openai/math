module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ride.Fare
public import OAI.NumberTheory.Langlands.LatticeModifications.Ride.RideShelf
public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Shipment.Rebate
public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Shipment.Sight
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Shipment.Sees

/-!
# Physical shipments

Scalar richness of Era shipments and regional pricing follow from
viewport reading of pressure envelopes via Epic.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ride
open Epic Filter Mirror
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F] [GenericKit.{0}] [VelocityKit.{0}]
  {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
  {S : FieldSetup F} {l : S.Scope p}
  {H : Fleet R p} {fit : l.Quake → Prop} [Serre.Available.{0}]
  (d : Ride H fit)

/-- Gear fits inside viewing scope, on widths one. -/
def Allows (g : d.I → Gear) : Prop :=
  ∀ᶠ i in d.U.f, (g i).c.W ≤ d.v.W i

variable {d} {A : Badges} {g : d.I → Gear} {B : ∀ i, (g i).N}
  {m : Shipment g B (d.cap A)}

section
variable {M : Type*} (site : ∀ i, d.r.poses A i → M)

lemma Base.legit (b : d.Base) (e : A ⊆ d.mask) :
    Shipment.Legit d.U (d.cap A) (d.r.store A site) :=
  Shipment.legit _ (b.valid A e) fun _ _ _ h _ p => Station.Quay.mono p h

omit [Serre.Available.{0}] in
lemma Allows.fits (h : d.Allows g) : (d.r.store A site).Fits g d.v :=
  h.mono fun i hi => ⟨hi,d.width i⟩

lemma Base.constant_price (b : d.Base) (e : A ⊆ d.mask) (h : d.Allows g)
    (ok : (m.crate (d.r.store A site) d.U).Healthy)
    {c : ℝ} (deep : (m.crate (d.r.store A site) d.U).Deep c) :
    (m.crate (d.r.store A site) d.U).value (fun _ => c) = c * d.t.sched.harvest A :=
  (Shipment.sees_value (f := fun _ => c) (h.fits site) (b.valid A e) ok
    ⟨fun _ => deep.1, _, deep, fun _ => le_rfl⟩
    (fun _ _ => tendsto_const_nhds)).symm.trans ((b.shelf A e).height deep.1)
end

variable {Z : Finset ℕ} {σ : Type} (L : Legend l d.y Z σ)

abbrev shop (A) := d.r.store A (fun _ => L.loc)

omit [Serre.Available.{0}] in
private lemma charges {a : L.O.Fee} (room : (m.crate (shop L A) d.U).Room a) :
    (shop L A).Charges a (d.fee L A a) := by
  obtain ⟨h,c,-,le⟩ := room
  intro x _
  let f := (shop L A).fare a
  let r : _ → Set.Icc 0 c := fun s => ⟨f s, h _,le _⟩
  have t : Tendsto f x.f (𝓝 (x.read r).val) :=
    (continuous_subtype_val.tendsto _).comp (x.tendsto_read r)
  rwa [show d.fee L A a x = _ from t.limUnder_eq]

lemma Base.receipt (b : d.Base) (e : A ⊆ d.mask) (h : d.Allows g)
    (ok : (m.crate (shop L A) d.U).Healthy)
    {a : L.O.Fee} (room : (m.crate (shop L A) d.U).Room a) :
    ∃ E, (m.crate (shop L A) d.U).Full a E ∧ m.Captures d.v (d.still L A a) E := by
  have v := b.valid A e
  obtain ⟨X,E,forms,full,cap⟩ :=
    Shipment.sees (h.fits _) v ok room (charges L room)
  have eq : d.still L A a = X := (d.still_eq L v a).trans forms.env
  rw [eq]
  exact ⟨E,full,cap⟩

lemma Base.value (b : d.Base) (e : A ⊆ d.mask) (h : d.Allows g)
    (ok : (m.crate (shop L A) d.U).Healthy)
    {a : L.O.Fee} (room : (m.crate (shop L A) d.U).Room a) :
    (m.crate (shop L A) d.U).value a = rk (d.still L A a) := by
  rw [d.still_eq L (b.valid A e)]
  exact (Shipment.sees_value (h.fits _) (b.valid A e) ok room (charges L room)).symm

variable {L}

lemma Base.ship_fiscal (b : d.Base) (hl : L.Honest) (e : d.ok Z A)
    (fare : d.Fare L A) (h : d.Allows g)
    (ok : (m.crate (shop L A) d.U).Healthy) :
    (m.crate (shop L A) d.U).Fiscal L.O (L.width d.t A) where
  healthy := ok
  wide := hl.width d.climate.toLegal
    ((Finset.image_mono _ e.sub).trans d.valid.face) e.slots
  pay r w := by
    rw [b.value L e.sub h ok r]
    exact fare.pay w r.1
  leak r s f := by
    rw [b.value L e.sub h ok r, b.value L e.sub h ok s]
    exact fare.leak f r.1 s.1

end OAI.NumberTheory.Langlands.LatticeModifications.Ride
