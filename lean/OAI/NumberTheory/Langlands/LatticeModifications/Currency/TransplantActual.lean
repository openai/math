module

public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Readout
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.PairScalar

/-!
# Read an actual deal
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency

open Pair
open scoped Ac
set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false


variable {R : Ac.{0}} [Tensor R] [Abel R] [Measured R] [TensorMeasured R] [QuantAPI]
    {M : Type} [GeneralizedBooleanAlgebra M] {x : Hall R} {y : Hall R}
    {d : Deal x y M} {bank : Bank R} {g : Booth x} {h : Booth y}

lemma reading_bill (hd : d.Good bank) (a : d.Accounts bank)
    (hg : g.Good) (hh : h.Good)
    {χ : x.cat → ℝ} {ψ : y.cat → ℝ}
    (qx : Quoted g.station bank χ) (qy : Quoted h.station bank ψ) (Ω : M) :
    Reading g.station h.station (imprint g h d) bank Ω χ ψ (d.bill bank Ω χ ψ) := by
  have t := a.law g h hg hh
  exact {
    closed := hd.closed
    credit i j := hd.credit (g.idx i) (h.idx j)
    smallX := hg.projects.ok.finite
    smallY := hh.projects.ok.finite
    refine := t.refine Ω
    copies hf := (t.session hf).copies
    copies' hf := (t.session hf).copies'
    ok p := by
      obtain ⟨_,f,rfl⟩ := t.refine _ p
      exact (t.session f).ok 0
    valid hf hp hq := by
      rw [(a.account _).eq hg hh qx qy, ← t.value qx qy hf]
      exact (t.session hf).bracket_pair hp hq
  }

theorem reading_ink (hd : d.Good bank) (a : d.Accounts bank)
    (hg : g.Good) (hh : h.Good)
    {χ : x.cat → ℂ} {ψ : y.cat → ℂ}
    (qx : CQuoted g.station bank χ) (qy : CQuoted h.station bank ψ) (Ω : M) :
    ColorReading g.station h.station (imprint g h d) bank Ω χ ψ (d.ink bank Ω χ ψ) :=
  ⟨_,_,_,_,
   reading_bill hd a hg hh qx.1 qy.1 Ω,
   reading_bill hd a hg hh qx.2 qy.2 Ω,
   reading_bill hd a hg hh qx.1 qy.2 Ω,
   reading_bill hd a hg hh qx.2 qy.1 Ω, rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Currency
