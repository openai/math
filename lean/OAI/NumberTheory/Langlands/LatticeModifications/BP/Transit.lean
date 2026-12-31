module

public import OAI.NumberTheory.Langlands.LatticeModifications.BP.Flight
import OAI.NumberTheory.Langlands.LatticeModifications.Scene.CheckAcrossSample.CheckoutSample
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog.InPrint.SignTrace
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog.BookEuler
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute
import OAI.NumberTheory.Langlands.PriceCuts

/-!
# Returning from a trip

Given a uniform credit at the endpoints of a trip, the same credit is
available at its source.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.BP

open CategoryTheory DG Lab _root_.Filter
open Catalog (family)
open Venue (mix pool Crew Purse Writer)

variable [BookLaw]
    {ι κ I : Type} {L : Lab ι} {M : Lab κ}
    {m : Seal.Mode} {p : Route ι κ}
    {A : Scene L} {X : Gadget A M} {U : UFrame I} {C : I → Scene L}
    {Z : ∀ i, Gadget (C i) M}
    {w : Spec κ}


/-- The pool respects a constant reading, or a fixed change for twins. -/
theorem accurate_pool {y} (v : Crew U (fun i => (Z i).V)) (b : Purse U (fun i => (Z i).V) M.base y)
    (a : ∀ᶠ i in U.f, Accurate (Z i).V (Z i).twins (y i) w) :
    Accurate (mix U (fun i => (Z i).V)) (Paired U Z) (pool U (fun i => (Z i).V) y) w := by
  have := v.finite
  have g := v.stock.inPrint
  have s := b.cash.summable g
  have c := b.cash.take_isCharge g
  have lim := g.writer (a := w.writer) (f := fun _ => w.writer) (fun _ => tendsto_const_nhds)
  constructor
  · intro e x
    obtain ⟨z,⟨i⟩⟩ := g.valid.exists_rep x
    refine (IsCharge.iso c i).symm.trans (Eq.trans ?_ (congrArg w.writer (g.bench.χ_iso i)))
    refine tendsto_nhds_unique (s.tendsto g.valid z) ((lim z).congr' ?_)
    filter_upwards [a] with i a
    change (1 : ℝ) • Venue.promote (.id κ) w.writer ((Z i).V.P.χ _) = _
    rw [one_smul, Venue.promote_id]
    exact (a.prescribed e _).symm
  · rintro _ _ ⟨x,z,⟨i⟩,⟨j⟩,t⟩
    refine (congrArg₂ (· - ·) (IsCharge.iso c i) (congrArg w.writer (g.bench.χ_iso i))).symm.trans ?_
    refine Eq.trans ?_ (congrArg₂ (· - ·) (IsCharge.iso c j) (congrArg w.writer (g.bench.χ_iso j)))
    refine tendsto_nhds_unique ((s.tendsto g.valid x).sub (lim x))
      (((s.tendsto g.valid z).sub (lim z)).congr' ?_)
    filter_upwards [a, b.eventually, v.staffed, t] with i a b v t
    change y i _ - (1 : ℝ) • Venue.promote (.id κ) w.writer ((Z i).V.P.χ _) =
      y i _ - (1 : ℝ) • Venue.promote (.id κ) w.writer ((Z i).V.P.χ _)
    rw [one_smul, one_smul, Venue.promote_id]
    exact ((a.related v b).change _ _ t).symm

variable [Price.InitialAPI] [SealLaw] {r k : ℝ} {f : (A.sec m).C ⟶ (mix U (fun i => (C i).sec m)).C}
    {F : X.V.C ⟶ (mix U (fun i => (Z i).V)).C}

theorem Takes.money (d : Takes m p X U Z f F r)
    {z : ∀ i, ((C i).sec m).C.Obj → ℂ} (a : ∀ᶠ i in U.f, Score m p (Z i) w k (z i)) :
    Purse U (fun i => (C i).sec m) L.base z ∧
      Score m p X w k (f.collect r (pool U (fun i => (C i).sec m) z)) := by
  unfold Score at a
  obtain ⟨y,a⟩ := U.eventually_exists.mp a
  have fund := a.mono fun _ h => h.2.1
  have b : Purse U (fun i => (Z i).V) (p L.base) y := ⟨a.mono fun _ h => h.1, _, fund⟩
  have tend := a.mono fun _ h => h.2.2.1
  refine ⟨d.right.purse b tend, ?_⟩
  have l := d.left.license
  have v := d.right.target
  have mem := l.safe.maps_closed (L.tube_subset_ctube L.base_mem)
  obtain ⟨s,g⟩ := d.showG
  have leg := g.leg l v.mix
  have sale := d.left.sold.sold.tender (F.collect s (pool U (fun i => (Z i).V) y))
  rw [Scene.CheckAcrossSample.collect d.check d.left.ready l d.right d.run leg b sale tend]
  exact ⟨_, (b.pool v mem).isCharge.collect ..,
    (b.funds v mem fund).collect_quotes leg.base, sale,
    Accurate.collect l.toStaffed v.mix g
      (accurate_pool v (b.base v mem) (a.mono fun _ h => h.2.2.2)) d.carries⟩

theorem Trip.pull (d : Trip m p X U Z f r)
    {z : ∀ i, ((C i).sec m).C.Obj → ℂ} (a : ∀ᶠ i in U.f, Score m p (Z i) w k (z i)) :
    Score m p X w k (f.collect r (pool U (fun i => (C i).sec m) z)) := by
  obtain ⟨_,_,_,_,_,_,_,fly,t,rfl,rfl⟩ := d
  obtain ⟨b,h⟩ := t.money a
  have mem := L.tube_subset_ctube L.base_mem
  rw [(b.pool t.right.source mem).isCharge.collect_comp]
  exact fly.pull h

end OAI.NumberTheory.Langlands.LatticeModifications.BP
