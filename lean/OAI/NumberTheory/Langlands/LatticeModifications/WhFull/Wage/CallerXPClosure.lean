module

public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Wage.Ledger
public import OAI.NumberTheory.Langlands.LatticeModifications.EyeYear.Table
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.High

/-!
# Redemption at the record pairs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Wage

open _root_.CategoryTheory DG Lab Probe Filter
open Supply PIT Emission Oriel
open scoped Ac

section

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {P : Bonus.Port K T} {c : Seal.Mode} {r : Reader P c} {t : XP.Narrow P.x}
  {w : Word P} {γ : r.root ≅ gen P c w} {X : room P c}
  {a y : ℚ}

/-- Domestic sparse success per high total width implies domestic sparse
success per high test label. -/
private theorem sparse_of_once {g : X ⟶ gen P c w}
    (h : Stern.Once P.U P.F P.m c w (badge P t a y) g) :
    Sparse t P.U P.F a P.m c w y g := by
  let seed := P.F.pack (P.bill.grove.sheet w).tag.width
  obtain ⟨Y, h⟩ := h
  have tests := (enter_upper (P.F.supports_extend seed)).eventually h
  have mint : ∃ rate, Y.Good rate := by
    obtain ⟨_, e, rfl, _⟩ := tests.exists
    exact ⟨_, e.good⟩
  obtain ⟨rate, mint⟩ := mint
  refine ⟨Y, rate, mint, tests.mono ?_⟩
  rintro label ⟨e, rfl, total, rank, test⟩
  refine ⟨e.p, ?_, rank, e.S, e.live, e.ok, e.rcp, e.valid, test⟩
  erw [Stern.Eyed.qty, port, Playbill.plate_width] at total
  have pack := congrArg P.F.pack total
  rw [map_add, map_add, Face.pack_extend, Face.pack_extend] at pack
  exact add_left_cancel pack

private theorem issue [ClaimLaw]
    (table : EyeYear.Table t P.U P.F a P.m)
    (redeem : r.Redeems w γ) (hy : 0 ≤ y)
    (high : ∀ᶠ q in upper P.F, XP.Live P.F a q y)
    (sq : ∀ q, XP.Live P.F a q y → Squeezed P (badge P t a y) q) :
    Award r t a y w γ := by
  have sees {z B} {g : B ⟶ r.root} (h : Wh t P.U P.F a P.m c z w y (g ≫ γ.hom))
      (p) (site : r.live p) (u : r.ticket p) (Q) (live : XP.Live P.F a (r.qty p) y)
      (takes : r.Takes (r.qty p) (badge P t a y) Q) :
      r.Reads p site u Q g := by
    obtain ⟨e, total, -, -, link⟩ := redeem.link p site u
    rw [link _ _ (sq _ live) takes]
    rw [← total] at live
    obtain ⟨_, _, shows⟩ := table.sees h e.good e.S e.p live
    exact shows e.rcp e.valid

  have stout : Stout P (badge P t a y) := high.mono sq
  have claim := ClaimLaw.claim redeem stout
  have positive {z B} {g : B ⟶ r.root} (h : Wh t P.U P.F a P.m c z w y (g ≫ γ.hom)) :
      r.Positive (badge P t a y) g := by
    refine high.mono ?_
    rintro _ live p rfl site u Q
    exact sees h p site u Q live
  have sparse (hc : c.up) z {B} {g : B ⟶ r.root} (h : r.Sparse (badge P t a y) g) :
      Wh t P.U P.F a P.m c z w y (g ≫ γ.hom) :=
    table.sparse hc hy (sparse_of_once (claim.once h))

  refine ⟨sees, sq, stout, ?_, ?_⟩
  · exact fun hc z => ⟨sparse hc z, fun h => claim.sparse (positive h)⟩
  · exact fun hc z => ⟨fun h => sparse hc z (claim.sparse h), positive⟩

end

/-- The Exchange application of the redemption warrant.
Via the domestic record credential in EyeYear. -/
theorem awardLaw [ClaimLaw] [EyeYear.Atlas] : AwardLaw where
  award backed hy redeem := by
    have s := backed.choose_spec
    refine issue (EyeYear.Atlas.paid backed) redeem hy
      (upper_live s.age.nonempty s.lit.pos hy) ?_
    intro q live
    exact (s.lit.stretch q _ live q live.white le_rfl).2 false

end OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Wage
