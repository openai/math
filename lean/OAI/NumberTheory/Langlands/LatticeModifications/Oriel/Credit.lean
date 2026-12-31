module

import OAI.NumberTheory.Langlands.PriceCuts

public import OAI.NumberTheory.Langlands.LatticeModifications.BP.Credit
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Wh
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Service

/-! # Reading horizontal records under bare-paid credit -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe Filter

open Supply PIT Emission XP
open scoped Ac

variable [BookLaw] [SealLaw]

theorem Recover.wage {ι κ : Type} {L : Lab ι} {M : Lab κ}
    {A : Scene L} {m : Seal.Mode} {V : Venue M} {p : Route ι κ}
    {g : A.seed.Rep V.C.Obj} {q : V.C.Obj → ℂ}
    {z : (A.sec m).C.Obj → ℂ}
    {w Y} {b : Y ⟶ g.obj w} {X} {f : X ⟶ (A.gen m).obj w}
    (h : Recover A m V p g w b f) (t : A.Tender m V p g q z) (a : A.Ready)
    (l : V.License L p) (c : V.Through (p L.base) q) :
    z X = q Y ∧ z ((A.gen m).obj w) = q (g.obj w) := by
  obtain ⟨F,hf,i,e,-⟩ := h
  suffices r : ∀ {u v}, (F.h.obj u ≅ (V.delay L p).h.obj v) → z u = q v from
    ⟨r e,r (Graph.Rep.isoAt i w)⟩
  intro u v j
  rw [← t.via a l c hf, DMap.collect_apply, IsCharge.iso (l.late c).isCharge j]
  exact congrFun (l.collect c) v



variable [Service] [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  {t : Narrow x} {U : UFrame I} {b : x.Buttons} {s : ℕ → ℕ} {m : T.Records}
  {F : Face} {a : ℚ} {c z : Seal.Mode}
  {w : (x.scene U F m).seed.Obj} {y : ℚ} {B : (x.venue U c F m).C.Obj}
  {f : B ⟶ ((x.scene U F m).gen c).obj w}
  {g : (x.venue U c F m).C.Obj → ℂ} {k : ℝ}

theorem Wh.none (h : Wh t U F a m c z w y f) (hb : t.Backed U F a m b s)
    (cr : BP.Credit c (railPath F) (t.gadget U F a m z) none k g) :
    g B = g (((x.scene U F m).gen c).obj w) := by
  obtain ⟨_,r⟩ := h
  obtain ⟨q,cq,sq,tq,e⟩ := cr
  obtain ⟨r₁,r₂⟩ := r.wage tq (hb.valid c z).ready (hb.valid c z).license ⟨cq,k,sq⟩
  rw [r₁,r₂]
  exact e _ _ ⟨atYaw t U F a m w y,atYaw t U F a m w 0,rfl,rfl,rfl⟩


abbrev lightBill (t : Narrow x) (U : UFrame I) (F : Face) (a : ℚ)
    (m : T.Records) (z : Seal.Mode) (w : (x.scene U F m).seed.Obj) (y : ℚ) :=
  (t.venue U F a m z).P.χ (((t.scene U F a m).gen z).obj (atYaw t U F a m w y))

theorem Wh.some (h : Wh t U F a m c z w y f) (hb : t.Backed U F a m b s)
    {e : Venue.Writer (Option F)}
    (cr : BP.Credit c (railPath F) (t.gadget U F a m z) (some e) k g) :
    g B = e (lightBill t U F a m z w y) ∧
    g (((x.scene U F m).gen c).obj w) = e (lightBill t U F a m z w 0) := by
  obtain ⟨_,r⟩ := h
  obtain ⟨q,cq,sq,tq,read⟩ := cr
  obtain ⟨r₁,r₂⟩ := r.wage tq (hb.valid c z).ready (hb.valid c z).license ⟨cq,k,sq⟩
  exact ⟨r₁.trans (read _), r₂.trans (read _)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
