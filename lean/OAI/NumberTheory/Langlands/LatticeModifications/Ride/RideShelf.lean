module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ride.Fare
public import OAI.NumberTheory.Langlands.LatticeModifications.WageShelfLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Maker
import OAI.NumberTheory.Langlands.LatticeModifications.Ride.Program
import OAI.NumberTheory.Langlands.LatticeModifications.ProvincePaint

/-!
# Garage

Uniform base certification independent of activation.
-/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Ride

variable {F : Type} [Field F] [NumberField F] [GenericKit.{0}] [VelocityKit.{0}]
  {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
  {S : FieldSetup F} {l : S.Scope p}
  {H : Fleet R p} {fit : l.Quake → Prop} [Serre.Available.{0}]
  (d : Ride H fit)

structure Base : Prop where
  valid (A) (e : A ⊆ d.mask) : d.box.valid A
  shelf (A) (e : A ⊆ d.mask) :
    (d.box.surface A (valid _ e)).Shelf (d.r.Home d.U A) (d.t.sched.harvest A)

lemma base {T} (b : Fleet.BoxLaw.{0} H T) (h : H.ShelfLaw l fit) : d.Base := by
  obtain ⟨_,e⟩ := b l
  refine ⟨fun _ i => (d.license e).valid (d.station.mono i), fun A i => ?_⟩
  rw [← Terrain.wage]
  exact h d.r (fun _ => _) (fun i => (d.member i).has) (d.station.mono i)
    (fun j m => d.fitOn _ <| Finset.image_subset_image i m) (d.r.live_top d.U _) d.width _

end OAI.NumberTheory.Langlands.LatticeModifications.Ride
