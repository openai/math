module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Court.AuditCross
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.PoolMap
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute
import OAI.NumberTheory.Langlands.PriceCuts

/-!
# Pooling a caped family

Sources `V i` with a leg from their mix to `W`, all over the same
cone, all with charged bills with a fixed cap at the audit point.
After deferral of each `V i` and of `W`, the seats at the audit point
match in the ultraproduct sense, for any family of objects matchable
by the leg before deferral.

Indeed the delay legs of the sources pool into a second leg out
of the original mix, this time directly to the mix after deferral.
Both legs pay. Use the zigzag of `AuditCross` and that the seat
on a mix is already a target for the mixing of the seats.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak.Court
open DG _root_.CategoryTheory Lab Venue Filter Topology
open Catalog (family)

variable {ι κ I : Type} {U : UFrame I} {L : Lab ι} {M : Lab κ}

structure Troupe (U : UFrame I) (V : I → Venue M) (L : Lab ι) (p : Route ι κ)
    (x : ∀ i, (V i).C.Obj → ℂ) (z : ι → ℂ) (k : ℝ) : Prop where
  crew : Crew U V
  cape (i) : Cape (V i) L p (x i) z k

namespace Troupe

variable {V : I → Venue M} {p : Route ι κ} {x : ∀ i, (V i).C.Obj → ℂ}
  {z : ι → ℂ} {k : ℝ} (v : Troupe U V L p x z k)
include v

private lemma one : ∃ i, Cape (V i) L p (x i) z k :=
  (show ∀ᶠ i in U.f, Cape (V i) L p (x i) z k from .of_forall v.cape).exists

lemma safe : p.Safe L M :=
  let ⟨_,h⟩ := v.one
  h.license.safe

lemma spot : z ∈ L.ctube :=
  let ⟨_,h⟩ := v.one
  L.tube_subset_ctube h.tube

lemma funds : ∀ᶠ i in U.f, (V i).Funds (p z) k (x i) :=
  .of_forall fun i => (v.cape i).funds

lemma purse : Purse U V (p z) x :=
  ⟨.of_forall (fun i => (v.cape i).through.isCharge), _, v.funds⟩

lemma defer [BookLaw] : Troupe U (fun i => (V i).defer L p) L (.id ι)
    (fun i => (V i).late L p (x i)) z k := by
  obtain ⟨_,h⟩ := v.one
  have := h.license.localFinite
  have := v.crew.finite
  exact ⟨⟨v.crew.ci, inferInstance, v.crew.degree, v.crew.bench.mono
    (fun _ b => (stock_deferCat b v.safe).inPrint.bench)⟩,fun i => (v.cape i).defer⟩

variable [Price.InitialAPI]

lemma base : Purse U V M.base x :=
  v.purse.base v.crew (v.safe.maps_closed v.spot)

variable [BookLaw]

lemma summable : (family U V).bup.Summable x :=
  v.base.cash.summable v.crew.stock.inPrint

lemma pooled : Cape (mix U V) L p (pool U V x) z k := by
  obtain ⟨_,h⟩ := v.one
  have := h.license.localFinite
  exact ⟨v.crew.mix.license v.safe,h.tube,h.nn,
    (v.purse.inland v.crew v.safe v.spot L.base_mem).pool v.crew
      (v.safe.maps_closed (L.tube_subset_ctube L.base_mem)),
    v.purse.funds v.crew (v.safe.maps_closed v.spot) v.funds⟩

variable {W : Venue M} {y : W.C.Obj → ℂ} (w : Cape W L p y z k)
include w

lemma collects {G : (mix U V).C ⟶ W.C}
    (c : ∀ t : (family U V).bup.pre.Obj,
      Tendsto (fun i => x i (t.1 i)) U.f (𝓝 (y (G.obj ((family U V).bup.ob t))))) :
    G.collect 1 y = pool U V x := by
  rw [DMap.collect_one]
  funext X
  have s := v.crew.stock.inPrint.valid
  obtain ⟨t,⟨e⟩⟩ := s.exists_rep X
  change y (G.h.obj X) = _
  rw [← w.through.isCharge.iso (G.h.mapIso e), ← v.pooled.through.isCharge.iso e]
  exact tendsto_nhds_unique (c t) (v.summable.tendsto s t)

theorem joint {G} (g : (mix U V).Leg W M (.id κ) (.id κ) G 1)
    (pay : G.collect 1 y = pool U V x)
    (t : (family U V).bup.pre.Obj) {X : ∀ i, (V i).C.Obj} {Z : W.C.Obj}
    (src : ∀ i, Nonempty (t.1 i ≅ X i))
    (dst : Nonempty (G.obj ((family U V).bup.ob t) ≅ Z)) :
    Knot.Joint U k (fun i => lateSeat (V i) L p (x i) z)
      (fun i => ((V i).delay L p).obj (X i))
      (lateSeat W L p y z) ((W.delay L p).obj Z) := by
  have b := v.defer
  have poolLeg : PoolLeg U V (fun i => (V i).defer L p) p (fun i => (V i).delay L p) 1 :=
    ⟨v.crew,b.crew,v.safe,.of_forall fun i => (v.cape i).license.leg⟩
  have collects := poolLeg.collect b.base (.of_forall fun i =>
    (v.cape i).license.collect (v.cape i).through)
  obtain ⟨Y,rep,e⟩ := rep_via poolLeg.via t
  refine seat_joint b.crew b.summable w.tube Y (fun i => ?_) ?_
  · exact ⟨(((V i).delay L p).h.mapIso (src i).some).symm ≪≫ (rep i).some⟩
  · exact zigzag v.pooled w b.pooled (b.crew.stock.inPrint.complete w.tube)
      poolLeg.leg collects g pay e dst

end Troupe
end OAI.NumberTheory.Langlands.LatticeModifications.Peak.Court
