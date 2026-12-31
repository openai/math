module

public import OAI.NumberTheory.Langlands.TraceAPI
import OAI.NumberTheory.Langlands.FRep.TraceRestriction
import OAI.NumberTheory.Langlands.FRep.UniformExtension
import OAI.NumberTheory.Langlands.FRep.Detect
import OAI.FieldTheory.Langlands.Fixed
import OAI.NumberTheory.Langlands.FRep.GlobalBasic
import OAI.NumberTheory.Langlands.LField.Basic

/-!
# A single field for label traces

We upgrade any individual rationality result on labels to a single number field.
We first uniformize in labels using finite detectors for the pointwise character
equalizer test, then uniformize in base extensions by the unique continuation
argument for the finite-type coefficient algebra. Both finiteness results are via
Noetherianity.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Trace

open FieldTheory.Langlands
open Cardinal _root_.Filter

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
variable (X : FRep (QpBar p) (AbsGal F)) (ι : AlgClosure ℚ →+* QpBar p)

lemma labels
    (h : ∀ V, X.TensorGenerated V →
      ∃ D : IntermediateField ℚ (AlgClosure ℚ), FiniteDimensional ℚ D ∧ V.TraceField ι D) :
    ∀ᶠ E : LField in atTop, ∀ V, X.TensorGenerated V → V.TraceField ι E.subfield := by
  obtain ⟨s, hs⟩ := X.exists_char_detectors
  have he : ∀ᶠ E : LField in atTop, ∀ y : s, y.val.val.TraceField ι E.subfield := by
    refine eventually_all.mpr fun y => ?_
    obtain ⟨D, hD, hy⟩ := h y.val.val y.val.prop
    exact (eventually_ge_atTop (⟨D, hD⟩ : LField)).mono fun _ hlt => hy.extend hlt
  filter_upwards [he] with E he V hv
  unfold FRep.TraceField at he
  filter_upwards [eventually_all.2 he] with v hval
  let : Algebra E (QpBar p) := (ι.comp E.emb).toAlgebra
  have hc : ℵ₀ < #(QpBar p) := by
    obtain ⟨e⟩ := exists_padic_complex_equiv p
    rw [mk_congr e.toEquiv, mk_complex]
    exact aleph0_lt_continuum
  have fix (σ : QpBar p ≃ₐ[E] QpBar p) : σ (V.aFrobTrace v) = V.aFrobTrace v := by
    refine hs v.aFrob σ.toRingEquiv.toRingHom ?_ V hv
    intro Y hY
    obtain ⟨t, ht, hYt⟩ := hval ⟨Y, hY⟩
    obtain ⟨u, rfl⟩ := LField.mem_subfield.mp ht
    change σ (Y.val.aFrobTrace v) = Y.val.aFrobTrace v
    change Y.val.aFrobTrace v = algebraMap E (QpBar p) u at hYt
    rw [hYt, σ.commutes]
  have := countable_of_isAlgebraic ℚ E
  obtain ⟨u, hu⟩ := mem_range_of_fixed hc _ fix
  exact ⟨E.emb u, E.emb_mem_subfield u, hu.symm⟩

public theorem uniformFieldTheorem : UniformFieldTheorem := by
  constructor
  intro F _ _ p _ X ι hX h
  have : ∀ᶠ E : LField in atTop, X.UniformTraceField ι E.subfield := by
    refine (X.eventually_all_extensions (fun E _ _ _ _ Y => Y.TraceField ι E.subfield)
      ?_ ?_).mono (fun _ h _ _ _ f V => h _ f V)
    · intro K _ _ f
      exact labels _ _ (fun V => h f)
    · intro K L _ _ _ _ f g Y Z hY hZ E hE
      exact (hE.galRes g ((hX.galRes f).finitelyRamified.tensorGenerated hY)).iso hZ.symm
  obtain ⟨E, he⟩ := this.exists
  exact ⟨E.subfield, E.finite, he⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Trace
