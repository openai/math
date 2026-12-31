module

public import OAI.NumberTheory.Langlands.Lot
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Beacon.Postal
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Beacon.Postage
public import OAI.NumberTheory.Langlands.LatticeModifications.Arcade
public import OAI.NumberTheory.Langlands.LatticeModifications.Plumage
public import OAI.NumberTheory.Langlands.WireSys.Attained
import OAI.NumberTheory.Langlands.LatticeModifications.PointHinge
import OAI.NumberTheory.Langlands.LatticeModifications.Batch.Pinch
import OAI.NumberTheory.Langlands.LatticeModifications.PointKiln

/-! Seal leases by installed hub and mail deletion. -/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Beacon

open Batch Terrain _root_.Filter
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {B : Backdrop} {I : Type} [GenericKit.{0}] [VelocityKit.{0}]
  {o : Beacon B I} {l : S.Scope o.p} {D : Daylight S}
  {y : ℕ → S.QuakeShape} {U : UFrame I} {T : I → Terrain l y}
  {t : Terrain l y} {z z' : I → Badge → ℕ} {A : Badges}
  {j : ℕ} {f : Fleck (fun i => (T i).venue) j} {a : ℝ}

variable [Serre.Available.{0}]

private lemma zoom (e : Aligned A z z')
    (h : ∃ hc : (o.cap T t z A).Valid U, (o.lease T t z A f).Settled hc a) :
    ∃ hc : (o.cap T t z' A).Valid U, (o.lease T t z' A f).Settled hc a := by
  let pick (c : ∀ i : I, Capsule (fun _ => o.C i) (fun j => (T j).venue.Pose A.slots)) :
      Capsule o.C (fun j => (T j).venue.Pose A.slots) :=
    ⟨fun i => (c i).bundle i, fun i => (c i).cut i, fun i => (c i).mass i,
      fun i => (c i).unit i, fun i => (c i).mass_pos i, fun i => (c i).unit_pos i⟩
  let P (c : Capsule o.C (fun i => (T i).venue.Pose A.slots)) (area) :=
    ∃ hc : c.Valid U, Lease.Settled ⟨area,(o.lease T t z A f).r⟩ hc a
  have c := congrArg pick (funext fun i => e.cap (o.out i) T t)
  exact (congrArg₂ P c (funext fun i => congrFun (e.spot (o.out i) T t f) i)).mp h

variable [∀ i, (o.out i).sys.Attained]

/-- Settlement at any scoreless station, via deletion. We need overall
validity and passive fills, roof for this fleck over all valid words on
this same slot, shallow payment on the job itself and sufficiently good
tickets in expanded words. -/
private lemma settled_of_ticket [U.CI] {r : Station I l y} {f : Fleck r.v j}
    (proj : ∀ i, Transverse.Strong (o.out i).sys.mass)
    (s0 : r.s0.score = 0) (score : ∀ i, (r.s i).score = 0)
    (hA : r.Valid U A) (sl : A.slots = {j}) (hf : f.Cased U)
    (valid : ∀ {G}, r.Valid U G → (o.capX r G).Valid U)
    (plum : ∀ {W G}, r.Valid U W → G ⊆ W → o.Plumage r U G ∧
      ∃ k, ∀ᶠ i in U.f, ∀ x, rk ((o.capX r G).cut i x) ≤ k * (o.capX r G).mass i)
    (roof : ∀ {G} (hG : r.Valid U G), G.slots = {j} →
      ∀ v : Viewport U, v.Macro → (o.leaseX r G f).Roof (valid hG) v)
    (shallow : ∀ u ∈ Set.Ioo 0 a,
      ∃ v : Viewport U, v.width = 1 ∧ ∃ d > 0, (o.leaseX r A f).Paid (valid hA) v d u)
    (post : ∀ u ∈ Set.Ioo 0 a, ∀ η > 0, ∃ W, o.TicketX r U A f u η W) :
    (o.leaseX r A f).Settled (valid hA) a := by
  let L := o.leaseX r A f
  have triumph u (hu : u ∈ Set.Ioo 0 a) : L.Triumph (valid hA) u := by
    have fill (η : ℝ) (he : 0 < η) :
        Nonempty (L.Relay U u η) ∧ L.job.Silver U u η ∧
        ∀ θ > η, ∃ x, L.job.Strong U u x ∧ L.job.Small U u x θ := by
      obtain ⟨W,tic⟩ := post u hu η he
      have sw := tic.slots.trans sl
      have cat : CatWords A (W \ A) W :=
        ⟨Finset.disjoint_sdiff,Finset.union_sdiff_of_subset tic.sub⟩
      have coat : Coat (O := o.out) U L.job (o.leaseX r W f).job (o.bridgeX r cat) := by
        obtain ⟨_,hb,fast⟩ := tic.fast
        -- G = W \ A needn't have its own validity after deleting the fastest chip.
        obtain ⟨fill,cost⟩ := plum tic.valid cat.right
        have pass := o.overcoatX r cat tic.valid sl sw hb fast f hf s0 score fill
          (valid hA) cost
        rw [seamX_eq] at pass
        exact pass
      obtain ⟨_,sm,big,cap⟩ := tic.sensor
      obtain ⟨_,pay⟩ := tic.paid
      have keep := Batch.keep coat proj hu.1 big sm cap
      exact ⟨keep.relay (roof tic.valid sw) pay, keep.silver,
        fun _ => solo coat proj hu.1 big sm⟩
    exact Lease.triumph (roof hA sl) hu.1 (fun _ h => (fill _ h).1) (shallow u hu)
      (fun _ h => (fill _ h).2.1) (fun _ h => (fill _ (half_pos h)).2.2 _ (half_lt_self h))
  have top := roof hA sl (.one U) ⟨1,one_pos,.of_forall fun _ => le_rfl⟩
  exact ⟨top.continuous.continuousOn,top.mono.mono (fun _ h => h.1),
    fun v hv _ hd _ hu => (triumph _ hu).paid v hv hd, fun hu => (triumph _ hu).witness⟩

public lemma RayLaw.light (b : o.RayLaw l D)
    (proj : ∀ i, Transverse.Strong (o.out i).sys.mass)
    (law : ∀ i, (o.vox i).RankLaw)
    (plum : ∀ {y' : ℕ → S.QuakeShape} {U : UFrame I} {r : Station I l y'} {G},
      (∀ i, (r.s i).score = 0) → ∀ {W}, r.Valid U W → G ⊆ W → o.Plumage r U G) :
    o.Light l D where
  toRayLaw := b
  settled {_ U r _ _ _ _} m s0 score post := by
    have : U.CI := let ⟨_,h⟩ := m.nonempty; (m.valid.flight.big _ h).ci
    obtain ⟨_,fl⟩ := m.firstLight
    refine ⟨_,settled_of_ticket proj s0 score m.valid m.slots (fl.cased m.native)
      b.valid ?_ (fun h s _ => b.roof h m.ordinary s m.native fl)
      (fun _ => b.shallow m) post⟩
    intro W G v sub
    refine ⟨plum score v sub, 1, .of_forall fun i x => ?_⟩
    rw [one_mul]
    exact (r.cut_le ⊤ G i (law i) x).trans <| (r.lot_le ..).trans_eq (r.quota_eq ..)

variable (b : o.Bright l D) (post : o.Mail l D)
include b post

private lemma settled_here (m : D.Morn U T t z A f a)
    (k : Anchored U T t A f) (n : Normalized U z A) :
    ∃ hc : (o.cap T t z A).Valid U, (o.lease T t z A f).Settled hc a := by
  have : U.CI := ⟨_,m.flight.serial m.nonempty⟩
  obtain ⟨_,fl⟩ := m.firstLight
  refine ⟨_,settled_of_ticket b.projects (r := land T t z) rfl (fun _ => rfl)
    m.valid m.slots (fl.cased m.native) b.valid
    (fun v sub => ⟨b.feathers (v.mono sub), (b.valid (v.mono sub)).cut_le⟩)
    (fun h s _ => b.roof h m.ordinary s m.native fl) ?_ ?_⟩
  · obtain ⟨_,_,_,_,fit⟩ := k
    exact fun _ => b.shallow m (fit.mono (Finset.subset_insert ..))
  · intro _ hu η he
    obtain ⟨W,tic⟩ := post m k n hu η he
    exact ⟨_,⟨tic.sub,tic.slots,tic.flight,tic.fast,tic.valid,tic.paid,tic.sensor⟩⟩

public lemma settles_of_mail : o.Settles l D := by
  intro _ _ _ _ _ _ _ _ _ fit m
  refine settle_unpeg o ?_ m fit
  intro _ _ _ m k
  obtain ⟨_,e,n⟩ := normalize m.flight m.slots
  exact zoom e.symm (settled_here b post (e.morn m) k n)

end OAI.NumberTheory.Langlands.LatticeModifications.Point.Beacon
