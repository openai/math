module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stern.Registry
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Resolve
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Flow
import OAI.NumberTheory.Langlands.LatticeModifications.Stern.Rules

/-!
# Seeing once suffices

Given a positive record, a single rank-one test per high width (all in
the same good Mint) suffices to characterize it. Indeed transfer
agreement to an entire exhibit via natural isomorphisms of evaluations.
-/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Stern

open _root_.CategoryTheory DG Lab Probe _root_.Filter
open Supply PIT Emission Oriel XP
open scoped Ac

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {c : Seal.Mode}
  {w : (x.scene U F m).seed.Obj}

variable {X B : (x.venue U c F m).C.Obj}
  {f : X ⟶ seed U F m c w} {g : B ⟶ seed U F m c w}
  {P : Paint x m}


-- Composite evaluations.
set_option backward.isDefEq.lazyProjDelta false

private theorem label_eq {p q : (Oriel.bare x U F m).test.Packet}
    (h : (port U F m w p).tag.width = (port U F m w q).tag.width) :
    (Oriel.bare x U F m).test.label p = (Oriel.bare x U F m).test.label q := by
  erw [port,port,Playbill.plate_width,Playbill.plate_width] at h
  exact congrArg F.pack (add_left_cancel h)

variable {Y : Mint (Oriel.bare x U F m).studio.heart}

theorem of_beam [RoofLaw]
    {σ : Type} [Fintype σ] {d : σ → ℕ}
    (ranked : (Oriel.bare x U F m).test.Ranked)
    (D : Exhibit w c Y d) (v : Vivid D.lamp)
    (p : Pos U F m c w P f)
    (h : ∀ᶠ t in atTop, ∃ e : Eyed U F m c w,
      e.Y = Y ∧ e.qty = D.width t ∧ (Oriel.bare x U F m).test.rank e.p = 1 ∧
      e.Shows P g) :
    Pos U F m c w P g := by
  suffices eq : Same g f by
    rw [pos_iff]
    filter_upwards [pos_iff.mp p] with u hu
    exact hu.change (eq.map _)
  suffices k : ∀ᶠ t in atTop, Green Y.metal ((D.ev t).map f) ∧
      Same ((D.ev t).map g) ((D.ev t).map f) from
    v.same (k.mono fun _ l => l.1) (k.mono fun _ l => l.2)
  filter_upwards [D.wide.eventually p, h] with t ps ht
  obtain ⟨e,y,wid,r,b⟩ := ht
  have a := ps e wid
  subst Y
  change Profile e.markIso (e.claim P) (e.seen.map f) at a
  change Profile e.markIso (e.claim P) (e.seen.map g) at b
  let j : D.ev t ≅ e.seen :=
    D.through t ≪≫
      (seenIso ranked (label_eq wid.symm) ((D.pin.rank t).trans r.symm)).some
  exact ⟨back_green j (a.green e.good), back_same j (b.same a)⟩

theorem once_iff [CastLaw] [Service] [OpenWater] [HarborCore]
    [MonocleAPI] [CanvasLaw] [DayLaw] [HoodAPI]
    {t : Narrow x} {a : ℚ} {b s} (hb : t.Backed U F a m b s)
    (p : Pos U F m c w P f) :
    Pos U F m c w P g ↔ Once U F m c w P g := by
  have pr := hb.choose_spec.age.polished.toProduction
  constructor
  · intro pg
    have y := (Oriel.bare x U F m).studio.heart.master.toGood
    refine ⟨(Oriel.bare x U F m).studio.heart.mint, ?_⟩
    filter_upwards [alive hb c w, pg] with q k h
    obtain ⟨e,width,r⟩ := k
    exact ⟨{e with Y := _, r := 1, good := y, S := (pr.valid.sightline c y).some},
      rfl,width,r,h _ width⟩
  · rintro ⟨Z,h⟩
    have : (Oriel.upper F).NeBot := by unfold Oriel.upper; infer_instance
    obtain ⟨_,e,y,-⟩ := h.exists
    subst Z
    obtain ⟨_,_,_,k,-,grow⟩ := (HoodAPI.hood hb).wheel
    let D := flowing c w k.cal.pencil pr grow e.good e.S
    exact of_beam pr.rich.toRanked D (D.vivid _ _ pr k.covers) p (D.wide.eventually h)

end OAI.NumberTheory.Langlands.LatticeModifications.Stern
