module

public import OAI.NumberTheory.Langlands.LatticeModifications.DeepFill
public import OAI.NumberTheory.Langlands.LatticeModifications.ProvinceDawn
public import OAI.NumberTheory.Langlands.LatticeModifications.Ride.Rise
import OAI.NumberTheory.Langlands.LatticeModifications.Ride.Poster
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Shipment.Sees

/-! # Depth strengthening trades at the same prices -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Mirror Epic Filter

variable {F : Type} [Field F] [NumberField F] [GenericKit.{0}] [VelocityKit.{0}]
  {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
  {S : FieldSetup F} {l : S.Scope p}
  {H : Fleet R p} {fit : l.Quake → Prop} {P : Legend.Patch l}

namespace Ride

variable {d : Ride H fit} {g : d.I → Gear} {b : ∀ i, Book (g i).N Badge}
  (k : d.Train g b) {Z : Finset ℕ} {σ : Type} (L : Legend l d.y Z σ)

private def port (A : Badges) (m : ℝ) : Store (d.r.poses A) L.O.S :=
  { shop L A with
    tier i n := {v | d.r.Allows A n i v ∧ v.Anchored m n} }

private lemma port_crate (A : Badges) (m : ℝ) :
    (Spark.ship k d.T d.t (H.ore S) A).crate (port L A m) d.U =
      Spark.deeper k d.U d.T (H.ore S) A (fun _ => L.loc) m := by
  unfold Shipment.crate Spark.deeper
  congr 1
  funext i
  unfold Shipment.stall Spark.stall
  congr 1
  · funext n
    ext v
    exact and_congr (d.t.land_allows ..) Iff.rfl
  · rw [Terrain.cap_mass]
    rfl
  · rw [Terrain.cap_unit]
    rfl

private lemma deeperShip [Serre.Available.{0}]
    (base : d.Base) (h : d.Allows g)
    {A} (e : d.ok Z A) (fare : d.Fare L A)
    {m : ℝ} (hm : 1 ≤ m)
    {B} (ship : Shipment g B (d.cap A))
    (ok : (ship.crate (shop L A) d.U).Healthy)
    (ok' : (ship.crate (port L A m) d.U).Healthy)
    {a} (v : L.O.Valid a) (room : (ship.crate (shop L A) d.U).Room a) :
    (ship.crate (port L A m) d.U).value a = (ship.crate (shop L A) d.U).value a := by
  have fit : (port L A m).Fits g d.v := h.mono fun i p => ⟨p,d.width i⟩
  have receipt : (port L A m).Charges a (d.fee L A a) := by
    obtain ⟨n,_,_,b⟩ := room
    exact fun x _ => d.tendsto_headline (fun _ => L.loc) n b x
  refine Eq.trans ?_ (base.value L e.sub h ok room).symm
  have room' : (ship.crate (port L A m) d.U).Room a := by
    -- Normalize midpoint to avoid defeq comparison of changed stores.
    have norm : 0 ≤ a ∧ ∃ x, (0 ≤ x ∧ ∀ᶠ i in d.U.f, 1 * x ≤ (g i).c.W) ∧
        ∀ y, a y ≤ x := room
    exact norm
  exact (Shipment.sees_value fit (base.valid A e.sub) ok' room' receipt).symm.trans
    (congrArg rk (fare.deep (base.valid A e.sub) v.mem _ (zero_lt_one.trans_le hm)))

private lemma deeper [Serre.Available.{0}]
    (base : d.Base) (h : d.Allows g)
    {A} (e : d.ok Z A) (fare : d.Fare L A) :
    let q := (wallet k L A).crate
    q.Healthy → ∀ a, q.Room a → L.O.Valid a →
      ∀ m : ℝ, 1 ≤ m →
        let q' := Spark.deeper k d.U d.T (H.ore S) A (fun _ => L.loc) m
        q'.Healthy → q'.value a = q.value a := by
  have ledger :
      (Spark.ship k d.T d.t (H.ore S) A).crate (shop L A) d.U =
      (wallet k L A).crate := Spark.ship_crate ..
  rw [← ledger]
  dsimp only
  intro ok a room v m hm
  rw [← port_crate]
  intro ok'
  exact deeperShip L base h e fare hm _ ok ok' v room

end Ride

lemma Fleet.Awake.deepFill [Serre.Available.{0}] {tune}
    (h : H.Awake fit P tune) (rig : H.Rigorous) : H.DeepFill fit P := by
  intro y I C _ _ _ _ _ _ _ _ _ U _ D f T t z g b mask k fits m
  choose V mem vox using fun i => rig.member (m.member i)
  have e : (fun i => (V i).vox) = D := funext vox
  subst D
  intro j _ σ L op A sub sl
  let d := Ride.start fit m.climate fits m.valid mem g
  have ok : d.ok {j} A := ⟨sub,
    Finset.image_nonempty.mp (show A.slots.Nonempty by rw [sl]; exact Finset.singleton_nonempty _),
    sl⟩
  exact Ride.deeper (d := d) k L (h.base d) (Ride.start_allows ..)
    ok ((h.housed d L op).fare ok)

end OAI.NumberTheory.Langlands.LatticeModifications
