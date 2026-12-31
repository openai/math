module

import OAI.NumberTheory.Langlands.LatticeModifications.Certify
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shade
public import OAI.NumberTheory.Langlands.LatticeModifications.Fenestration
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill.FeedAbacus
import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Matinee

/-! # Shadow window recipe for emulation -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Clippings
open _root_.CategoryTheory _root_.Filter Lab

variable {I J D ι : Type} [AddCommGroup D] {M : Machine J} {S : I → Type}
  {p : ∀ i, S i → J} {U : UFrame I} [Serre.Available.{0}]
  (c : Clippings U M p) (h : Heading D ι)
  (B : Playbill M D ι) (C : ∀ i, Playbill (M.retake (p i)) D ι)

abbrev frontBill := B.seat c.flat h
abbrev rowBill (i : I) := (C i).seat (c.row i) h

variable (E : AF B.reader.heart.C (Heart.step U (fun i => (C i).reader.heart)).C)

section
variable {T : Type} [SmallCategory T] (a : Abacus M D T)
  (b : ∀ i, Abacus (M.retake (p i)) D T)

abbrev Panes :=
  Fenestration U E (c.lift h.eff) (c.front B h a)
    (fun i => (b i).roll (c.rowBill h C i))
    (fun i => c.shade i (b i) h (C i).reader)

/-- To obtain sampling data it suffices to identify each live cell and its arrows. -/
def panes (k : c.Valid)
    (l : ∀ v t, (c.front B h a).live v t →
      ∀ᶠ i in U.f, (c.shade i (b i) h (C i).reader).live v t)
    (g : Heart.Coils U E (c.front B h a) (fun i => c.shade i (b i) h (C i).reader)) :
    c.Panes h B C E a b :=
  ⟨k.total _, fun i => c.window i (b i) h (C i), l, g⟩

end

variable {c h B C E}
open Probe
variable [CastLaw] [CanvasLaw] [Test.RFLaw] [PackLaw] [PileLaw]
  {σ : Type} [Fintype σ] {d : σ → ℕ}
  {a : Abacus M D (Line ℚ d)} {b : ∀ i, Abacus (M.retake (p i)) D (Line ℚ d)}
  {s : Stencil σ ι} {L : Lab ι} {m : Seal.Mode} {r : ℝ} {μ : I → ℝ}
  {n : ℕ} [U.CI]

-- Control projection unfolding.
set_option backward.isDefEq.lazyProjDelta false in
/-- Emulation from a high window and clip density. -/
theorem Panes.emulates (w : c.Panes h B C E a b)
    (e : E.Scales 1)
    (k : ((c.frontBill h B).scene L).Dense m (c.forget h.eff))
    (g : s.Covers L)
    (q : (a.roll (c.frontBill h B)).High)
    (t : Tendsto μ U.f (nhds r))
    (x : (c.frontBill h B).Polished L n)
    (y : ∀ᶠ i in U.f, (c.rowBill h C i).Polished L n)
    (u : a.Valid (c.frontBill h B) s r (.id _))
    (v : ∀ᶠ i in U.f, (b i).Valid (c.rowBill h C i) s (μ i) (.id _)) :
    let F := (c.frontBill h B).scene L
    let H := fun i => (c.rowBill h C i).scene L
    let A := Catalog.family U (fun i => (H i).sec m)
    c.Emulates (eff := h.eff) (F.sec m) A (F.gen m) (fun i => (H i).gen m)
      (c.emulate (eff := h.eff) (F.sec m) A (F.gen m) (fun i => (H i).gen m)) := by
  have := x.rich.finite
  intro F H A
  have z : ∀ᶠ i in U.f, ((H i).sec m).P.Bench n :=
    y.mono fun _ yi => yi.valid.bench m
  exact Fenestration.echo (a := F) (x := fun i => (H i).gen m) w e g
    (fun v => q ((c.forget h.eff).obj v))
    ((x.feeds m u).pre (c.forget _))
    k x.valid.ready (x.valid.bench m)
    z (Catalog.tiny_band w.total z (y.mono fun _ yi => yi.valid.tiny m)) t
    ((y.and v).mono fun _ yi => yi.1.feeds m yi.2)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Clippings
