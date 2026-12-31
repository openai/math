module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Frequency.Theorem
public import OAI.NumberTheory.Langlands.FrobeniusFunction.Translates
import OAI.NumberTheory.Langlands.TranslatesBasic
import OAI.ArithmeticGeometry.Langlands.PEmbeddingSurjective

/-!
# Passing from QpBar case to completion case

Also records finite-support justification for the signals and
choice-independence of unramified Frobenius values.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Frequency

open ArithmeticGeometry.Langlands

section

variable {α : ℝ} {a : FinPlace ℚ → ℂ}
  {E L : Type} [Field E] [Field L] [TopologicalSpace L]
  {q : E →+* L} {ι : E →+* ℂ} {c : AbsGal ℚ → L}

public theorem Data.frobeniusFunction (h : Data α a q ι c) :
    FrobeniusFunction c :=
  ⟨h.continuous, h.central, h.finite, h.ramified⟩

private theorem Data.map (h : Data α a q ι c)
    {L' : Type} [Field L'] [TopologicalSpace L'] (j : L →+* L') (hj : Continuous j) :
    Data α a (j.comp q) ι (fun g => j (c g)) := by
  have f := h.frobeniusFunction.map j hj
  refine ⟨f.continuous, f.central, f.finite, f.finitelyRamified, h.growth, ?_⟩
  obtain ⟨m, hm, H, hH, h⟩ := h.lift
  refine ⟨m, hm, H, hH, ?_⟩
  filter_upwards [h] with v hv
  obtain ⟨z, hi, hz, h'⟩ := hv
  exact ⟨z, hi, congrArg j hz, h'⟩

end

public theorem DGeneral.theoremD (hg : DGeneral) : TheoremD := by
  intro Φ α a E _ _ w ι c hΦ h hp
  let p : ℕ := (resChar w.Comp).val
  have : Fact p.Prime := ⟨(resChar w.Comp).property⟩
  obtain ⟨j⟩ : Nonempty (PEmbedding p w.Comp) := PEmbedding.nonempty_iff.mpr rfl
  exact hg Φ α a p E _ ι _ hΦ (h.map j.1 j.2.continuous) hp

/-- Thus in both `signal` and `norm_signal` the range is finite. -/
public theorem Family.finite {Φ} (h : Family Φ) {φ} (hφ : φ ∈ Φ) (x : ℝ) :
    {v : FinPlace ℚ | φ (Real.log v.q - x) ≠ 0}.Finite := by
  obtain ⟨R, _, hs⟩ := h.support
  refine ((PNT.ideals ℚ).through (Real.exp (x + R))).finite_toSet.subset fun v hv => ?_
  rw [Finset.mem_coe, PNT.Size.mem_through, ← Real.log_le_iff_le_exp ((PNT.ideals ℚ).pos v)]
  exact sub_le_iff_le_add'.mp (hs φ hφ (show Real.log v.q - x ∈ Function.support φ from hv)).2

public theorem aFrob_independent
    {F : Type} [Field F] [NumberField F] (v : FinPlace F)
    {B : Type*} (c : AbsGal F → B) (hc : ∀ x y, c (x * y) = c (y * x))
    (hi : ∀ i ∈ AbsGal.inertia v.Comp, ∀ g, c (g * v.loc.galMap i) = c g)
    (f : ClosureHom F v.Comp) (hf : f.base = algebraMap F v.Comp)
    (g : AbsGal v.Comp) (hg : AbsGal.degree _ g = Multiplicative.ofAdd 1) :
    c (f.galMap g) = c v.aFrob := by
  obtain ⟨σ, rfl⟩ := v.loc.exists_auto f hf.symm
  rw [ClosureHom.comp_galMap_apply, ClosureHom.auto_galMap_apply, hc, mul_inv_cancel_left]
  have h : (AbsGal.aFrob v.Comp)⁻¹ * g ∈ AbsGal.inertia v.Comp := by
    rw [AbsGal.mem_inertia, map_mul, map_inv, AbsGal.degree_aFrob, hg, inv_mul_cancel]
  rw [FinPlace.aFrob, ← hi _ h (v.loc.galMap (AbsGal.aFrob _)), ← map_mul, mul_inv_cancel_left]

end OAI.NumberTheory.Langlands.WeightMonodromy.Frequency
