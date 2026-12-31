module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Solver.Value
public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Readout
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Session.PreludeSpan
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.CadenceAPI.CadenceClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.QuantAPI.QuantClosure

/-!
# Compute at any authorized reading

Value warranty from the programming theorem (`Pair/Cadence`).
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Pair Pair.Cadence

attribute [local instance] QuantAPI.proved CadenceAPI.proved

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S] [TensorMeasured S]
  {M : Type} [GeneralizedBooleanAlgebra M]
  {bank : Bank S} {Q : Batteries S} {ω : M} {π : ℕ → Finpartition ω}

namespace Pair

private lemma solve {b c : Base S} {s t : Format} {x : Station b s} {y : Station c t}
    {g : Session x y} (ok : g.Good) (q : Q.Enough)
    {B : (b.cat → ℝ) →ₗ[ℝ] (c.cat → ℝ) →ₗ[ℝ] ℝ}
    (agrees : ∀ χ ψ, Powered g.bank x χ → Powered g.bank y ψ → B χ ψ = g.pair χ ψ) :
    Solver.Value g Q (complex B) where
  good := ok
  enough := q
  left χ h := (CadenceAPI.cadential ok).programs _ χ h q
  right ψ h := (CadenceAPI.cadential ok.swap).programs _ ψ h q
  tends {χ ψ _ _ _} hu hx hy hp hq := by
    have h : complex B (fun i => χ i) (fun j => ψ j) = (B χ ψ : ℂ) := by
      apply Complex.ext
      · change B χ ψ - B 0 0 = B χ ψ
        simp
      · change B χ 0 + B 0 ψ = 0
        simp
    rw [h, agrees _ _ hx hy]
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((CadenceAPI.cadential ok).anyLimit q hu hx hy hp hq)

/-- From accounts: compute at any good booth pair. -/
public theorem Deal.Accounts.solved
    {x : Hall S} {y : Hall S} {d : Deal x y M} (a : d.Accounts bank)
    {g : Booth x} {h : Booth y} (hg : g.Good) (hh : h.Good)
    (fine : d.Fine g h π) (q : Q.Enough) :
    Solver.Value (d.session g h bank π) Q (d.ink bank ω) := by
  have law := a.law _ _ hg hh
  apply solve (law.session fine) q
  intro χ ψ hx hy
  have px : Deal.Quoted bank g χ := ⟨1, hx.quotes⟩
  have py : Deal.Quoted bank h ψ := ⟨1, hy.quotes⟩
  exact ((a.account ω).eq hg hh px py).trans (law.value px py fine).symm

end Pair

namespace Currency

variable {b c : Base S} {s t : Format} {x : Station b s} {y : Station c t}
  {k : Imprint x.wire y.wire M} {χ : b.cat → ℂ} {ψ : c.cat → ℂ} {r : ℂ}

/-- From a color reading. Use the bilinear form at this fine sequence;
it computes **every** such reading here at quoted charges. -/
public theorem ColorReading.solved
    (h : ColorReading x y k bank ω χ ψ r) (hx : x.Good) (hy : y.Good)
    (fine : k.Fine π) (q : Q.Enough) :
    ∃ B, Solver.Value (k.session x y bank π) Q B ∧
      ∀ χ' ψ' r', ColorReading x y k bank ω χ' ψ' r' →
        CQuoted x bank χ' → CQuoted y bank ψ' → B χ' ψ' = r' := by
  obtain ⟨_, _, _, _, h₁, -⟩ := h
  have ok := h₁.session_good fine hx hy
  obtain ⟨B, prel⟩ := ok.prelude
  refine ⟨complex B, solve ok q (fun _ _ p₁ p₂ => ?_), ?_⟩
  · exact Session.Prelude.quotes ok prel p₁.quotes p₂.quotes
  · rintro χ' ψ' _ ⟨_, _, _, _, hr, hi, hri, hir, rfl⟩ px py
    rw [← prel (hr.result fine px.1 py.1), ← prel (hi.result fine px.2 py.2),
      ← prel (hri.result fine px.1 py.2), ← prel (hir.result fine px.2 py.1)]
    rfl

end Currency
end OAI.NumberTheory.Langlands.LatticeModifications
