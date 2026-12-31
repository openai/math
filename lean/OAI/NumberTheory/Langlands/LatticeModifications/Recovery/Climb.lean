module

public import OAI.NumberTheory.Langlands.LatticeModifications.Recovery.Bundle.Nest
import OAI.NumberTheory.Langlands.LatticeModifications.Recovery.Bundle.Intact.Square

/-!
# Lift from Ward generators

Extends the lift criterion of WardSale, here doing it on actual
sections not deferred sections.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Recovery

open _root_.CategoryTheory DG

private theorem wardRep {C : DGCat.{0}} [Stable C] (m : Collapse.Mark C)
    {G : Graph} {g : G.Rep C.Obj}
    (y : ∀ v, m.Ward (g.obj v)) :
    ∃ r : G.Rep (C.full m.Ward).Obj, Nonempty (r.post (C.ι m.Ward).arr.h ≅ g) := by
  let j := C.ι m.Ward
  have : j.h.Full := (C.reindex_qff _).full
  let x := fun v => (⟨_,y v⟩ : (C.full m.Ward).Obj)
  let r : G.Rep (C.full m.Ward).Obj := ⟨x, fun e => j.h.preimage (g.map e)⟩
  refine ⟨r, ⟨r.postIso j.hArr ≪≫ Graph.Rep.isoMk (fun _ => Iso.refl _) ?_⟩⟩
  intro u v e
  let f : j.h.obj (x u) ⟶ j.h.obj (x v) := g.map e
  exact (Category.comp_id _).trans
    ((j.h.map_preimage f).trans (Category.id_comp _).symm)

private theorem stable {C : DGCat.{0}} [Stable C] (m : Collapse.Mark C)
    {X Y} (w : m.Ward X) (e : X ≅ Y) : m.Ward Y := by
  have : IsIso (m.arrow X) := w
  suffices IsIso (e.hom ≫ m.arrow Y) from IsIso.of_isIso_comp_left e.hom _
  rw [m.naturality]; infer_instance

namespace Bundle

open _root_.CategoryTheory DG Lab _root_.Filter Wall
open Venue (mix mixMap PoolLeg)

variable {σ : Type} [Finite σ] {I : Type}
    {R : Roster} {S : Shape R} {Q : Counter S σ}
    {A : Scene (orthant σ)} {m : Seal.Mode}
    {U : UFrame I} (b : Bundle U Q)


variable {b}
    {f : (A.sec m).C ⟶ b.mixFlat.C}
    {p : (σ → ℂ) → Price b.ward.triCat}

private lemma Nest.complete_mode (h : b.Nest p) :
    ∀ ⦃z⦄, z ∈ (orthant σ).tube → m.Complete (p z) :=
  fun _ hz => m.complete (h.complete hz)

variable [BookLaw] [Price.InitialAPI]

omit [Price.InitialAPI] in
private lemma Square.full (s : b.Square) :
    ∀ ⦃z⦄, z ∈ (orthant σ).tube → m.Complete ((mix U s.D).P.price z) :=
  fun _ hz => m.complete (s.paid.target.stock.inPrint.complete hz)

/-- Price assignment on comparison target, using the same
generators from Ward or from scan. -/
private lemma Square.agreement (s : b.Square)
    (runs : A.Runs m b.mixFlat.P.price 1 f)
    {g} (c : A.Promise m U b.B b.n b.paid g (fun i => (b.P i).seed) f)
    {r : A.seed.Rep b.ward.Obj} (i : r.post b.insert.h ≅ g) :
    A.At m (mix U s.D).P.price (r.post (b.insert ≫ s.H).h) s.s (f ≫ s.K) where
  gen := by
    obtain ⟨j⟩ := c s.D s.paid.target.stock.inPrint.valid
      s.h s.k s.paid.via s.flat.via s.agrees
    exact ⟨j ≪≫ Graph.Rep.isoPost i.symm s.H.h ≪≫
      r.postIso (DMap.hComp b.insert s.H).symm⟩
  shows := by
    intro z hz
    simpa only [one_mul] using
      (runs hz).trans (s.flat.leg.shows s.flat.source.mix s.flat.target.mix hz)

variable [SealLaw]

theorem Nest.draw (h : b.Nest p) {d} (e : b.Intact f d) (v : A.Ready)
    {G : Graph} {k : G.Map A.seed} (dense : A.Dense m k)
    {g : G.Rep b.merger.C.Obj}
    (c : (A.pre k).Promise m U b.B b.n b.paid g (fun i => (b.P i).seed) (A.crop m k ≫ f))
    (y : ∀ w, b.sun.Ward (g.obj w)) :
    ∃ l, b.Revival f l ∧ Nonempty (((A.gen m).pre k).post l.h ≅ g) := by
  have := dense.iso
  have runs : (A.pre k).Runs m b.mixFlat.P.price 1 (A.crop m k ≫ f) := by
    intro z hz
    simpa only [one_mul] using ((v.crop m k).shows hz).trans (e.shows hz)
  obtain ⟨r,⟨i⟩⟩ := wardRep b.sun y
  have cmp (s : b.Square) := s.agreement runs c i
  let u := A.part m k p r
  have a : A.Part m k p r 1 u := by
    obtain ⟨s,sr,ss⟩ := e.square
    have t := cmp s
    rw [show s.s = 1 * s.r by rw [one_mul,sr,ss]] at t
    exact dense.part v h.complete_mode ((v.pre k).lift h.complete_mode s.full (h.paid s) t).1
  refine ⟨u ≫ b.insert, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro z hz
    obtain ⟨w,j⟩ := h.displays hz
    simpa only [one_mul] using (a.1 w).trans j
  · intro X
    refine stable b.sun (X := (u.obj X).val) (u.obj X).property ?_
    exact ((b.merger.C.ι _).hArr.app (u.obj X)).symm ≪≫
      ((DMap.hComp u b.insert).app X).symm
  · intro s
    apply (cancel_epi (A.crop m k)).mp
    rw [← Category.assoc, Category.assoc u, ← Category.assoc _ u]
    exact (v.pre k).unique s.full (cmp s) ((a.crop v).post (h.paid s))
  · intro s z hz
    rw [Category.assoc]
    simpa only [one_mul] using (a.1 hz).trans (h.paid s hz)
  · exact ⟨((A.gen m).pre k).postIso (DMap.hComp ..) ≪≫
      Graph.Rep.isoPost a.2.some b.insert.h ≪≫ i⟩

theorem Nest.revive (h : b.Nest p) {d} (e : b.Eligible f d) :
    ∃ v, b.Revival f v := by
  obtain ⟨_,_,d,_,c,y⟩ := e.rebate
  obtain ⟨_,a,_⟩ := h.draw e.toIntact e.full d c y
  exact ⟨_,a⟩

end Bundle
end OAI.NumberTheory.Langlands.LatticeModifications.Recovery
