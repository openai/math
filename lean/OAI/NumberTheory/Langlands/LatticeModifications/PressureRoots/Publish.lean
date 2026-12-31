module

public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Gazette
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Transcript
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Drum
public import OAI.NumberTheory.Langlands.LatticeModifications.WageShelfLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir.Citrus
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir.Wellspring
public import OAI.NumberTheory.Langlands.LatticeModifications.Fitting
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.VitalOne
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir.Alights
import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Reporter
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Supply
import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Files
import OAI.NumberTheory.Langlands.LatticeModifications.Frac

/-! Publishing the Gazette. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots

open Wall
open scoped Flume

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p}
    {w : Word l}

private lemma high (m : Threshold) :
    ∃ D : Diadem w.rise, D.Fits w.tags ∧ D.Opens ∧ D.High m := by
  have gal (i : w.a.slots) : Gallery (w.rise.quake w.tags i) := by
    rw [Word.tags, w.guard.quake]
    exact w.gallery i i.prop
  exact issue m w.rise w.tags (fun i => (gal i).tags) (fun i => (gal i).orders)

private lemma color :
    w.rise.split (w.guard.fresco w.s w.x ⊤ w.a) = w.printColor := by
  refine congrArg w.rise.split (funext fun i => ?_)
  rw [Rise.Guard.fresco, Word.pigment, Schedule.dab]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [show (⊤ : Reserve) b = ⊤ from rfl, WorkerSet.width_top, mul_one]

variable [GenericKit.{0}] [Serre.Available.{0}] [HaveLocale] [Flume]
    {K : LabelKit} {R : RateAtlas K} {f : Fleet R p} {Λ : Lab S p}
    {r : Reservoir}

public theorem publish [Campaign.HaveLandings] [Campaign.HaveLayout]
    (fills : Reservoir.wellspring.Fits r)
    (basic : r.citrus.Basic)
    (grafts : r.citrus.Grafts guild)
    (alights : r.Alights)
    (rad : r.citrus.Radiant)
    (vital : f.VitalOne.{0} l)
    (drum : ∀ b, Drum b f l r.citrus)
    (shelf : f.ShelfLaw l FieldSetup.Scope.Quake.Divided)
    (transcript : Transcript f Λ w) :
    Gazette w Λ r.min := by
  have rep : Reporter w Λ f r.citrus FieldSetup.Scope.Quake.Divided :=
    ⟨drum, rad, vital, shelf, files basic (fun _ => id), fun z hz => (w.gallery z hz).orders,
      transcript, color⟩
  refine ⟨l.trace_average _, rep.bulletin, high _, ?_⟩
  intro D fit hi op
  obtain ⟨k,hk⟩ := basic.issue D op hi
  have belted := fills.takes hk.2.1
  have belt : k.epoch.ledger = w.ledger D := belted.2
  have cloud : D.A.CloudReady (w.ledger D) :=
    belt ▸ (fills.cloudReady D.A hk.2.1 : D.A.CloudReady k.epoch.ledger)
  obtain ⟨_,approved,_⟩ := hk.2.2
  refine ⟨belted.1, ⟨_,belt⟩, cloud, ⟨_,approved⟩, ?_, ?_⟩
  · intro t ht
    obtain ⟨m,_,_,al⟩ := grafts hk ht
    obtain ⟨X,hx⟩ := m.nonempty
    exact ⟨al.valid,X,(al.active X).mp hx⟩
  · intro t ht X hx
    obtain ⟨m,hm,e,al⟩ := grafts hk ht
    have active := (al.active X).mpr hx
    rw [show w.view t X hx = w.column m active by
      unfold Word.view Word.column Crown.crop Crown.price
      rw [al.color, e, belt]]
    exact rep.edition hm fit active
      (fills.auction alights D.A hm.2.1 (D.stamp.active _ _ _ _ fit) X)

end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
