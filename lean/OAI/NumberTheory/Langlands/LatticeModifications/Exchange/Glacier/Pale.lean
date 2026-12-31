module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Glacier.Attractive
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Glacier.Aura
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Core
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Service

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Glacier

open Emission Supply PIT Pair Illum Borealis DG Lab Euler MvPolynomial
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} [Serre.Available.{0}] [Db.Law]
  {f : Starlight} {U : UFrame I} {e : Spool f U}
  {F : Face} {m : f.records I} {c : Seal.Mode}
  {wide : Qty → Prop} {x : Bare e F m c wide}


section

variable {O : Objective (f.years I) U F m} {g : Focus O}

theorem real (h : Perspective g) (hh : O.head.Valid F)
    (Z : O.C) (y : O.ι → ℚ) (hy : O.L.Pos (qr y)) :
    (eval (rc (qr y)) (O.venue.P.χ Z)).im = 0 := by
  obtain ⟨w,c,hw,rfl⟩ := hh.surj y
  obtain ⟨i,rfl,rfl⟩ := h.wide (a := O.all)
    ⟨hh.live_of_pos hw hy, trivial⟩
  exact congrArg Complex.im (h.charge i Z)

end

variable {pose : Qty → ℚ → Prop} {t : XP.Narrow (f.years I)} {a : ℚ}
variable {u : Paid e F m c t a pose} {b : (f.years I).Buttons} {s : ℕ → ℕ}
variable [CoreLaw] [XP.Service] [BookLaw]

theorem pale (hb : t.Backed U F a m b s) (u : Paid e F m c t a pose)
    (inert : f.W.Inert)
    {r : ℕ} (pos : r ≠ 0) {v : ℝ} {χ}
    (maker : Maker t U F a m c r v χ) :
    ∃ q, Earns t U F a m c r v χ q := by
  have night := CoreLaw.night inert hb c
  exact maker.earns pos (hb.valid c c)
    (real (night.movie u.finder).toPerspective night.routes.head)

omit [CoreLaw] [BookLaw] in
theorem paid_degree (hb : t.Backed U F a m b s) (u : Paid e F m c t a pose) :
    ∃ n, ∀ Z, (u.O.venue.P.χ Z).totalDegree ≤ n := by
  obtain ⟨n,hn⟩ := (hb.valid c c).license.bound
  exact ⟨n,hn.degree⟩

omit [CoreLaw] [BookLaw] in
theorem bare_direct [SealLaw] (hb : t.Backed U F a m b s) (up : c.up)
    (x : Bare e F m c wide) (z) (hz : z ∈ x.O.L.tube) :
    (x.O.venue.P.price z).DirectComplete :=
  ((hb.valid c c).ready.complete c hz).direct up

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Glacier
