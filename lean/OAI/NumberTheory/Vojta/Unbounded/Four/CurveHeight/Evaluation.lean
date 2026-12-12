module

public import OAI.NumberTheory.Vojta.Unbounded.Four.FunctionField.Divisor
public import OAI.NumberTheory.Vojta.Unbounded.Four.Arithmetic

/-!
# Arithmetic field containing given evaluations on a curve

For any fixed finite list of functions, off a finite set, up to fixed finite field extension
it suffices to include the evaluations of function-field generators.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight

open Filter

variable {F : Type} [Field F] [Algebra K F] [IsCurve F] [FinitenessOfSupport]

private lemma res_mem_aux (S : Set F) (hS : IntermediateField.adjoin K S = ⊤) (x : F) :
    ∀ᶠ a : Finset K × Place F in atTop ×ˢ cofinite, ∀ E : Num,
      (∀ y ∈ a.1, y ∈ E) → (∀ y ∈ S, a.2.res y ∈ E) → a.2.res x ∈ E := by
  classical
  have hx : x ∈ IntermediateField.adjoin K S := by rw [hS]; trivial
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact .of_forall fun _ _ _ h => h x hx
  | algebraMap c =>
    filter_upwards [tendsto_fst.eventually (eventually_ge_atTop ({c} : Finset K))]
      with a ha E hc _
    rw [Place.res_algebraMap]
    exact hc c (ha (Finset.mem_singleton_self _))
  | inv x _ ih =>
    filter_upwards [ih] with a ih E hc h
    rw [Place.res_inv]
    exact E.inv_mem (ih E hc h)
  | add x y _ _ ih jh =>
    filter_upwards [tendsto_snd.eventually (eventually_reg x),
      tendsto_snd.eventually (eventually_reg y), ih, jh] with a hx hy ih jh E hc h
    rw [a.2.res_add hx hy]
    exact E.add_mem (ih E hc h) (jh E hc h)
  | mul x y _ _ ih jh =>
    filter_upwards [tendsto_snd.eventually (eventually_reg x),
      tendsto_snd.eventually (eventually_reg y), ih, jh] with a hx hy ih jh E hc h
    rw [a.2.res_mul hx hy]
    exact E.mul_mem (ih E hc h) (jh E hc h)

public lemma res_mem (S : Set F) (hS : IntermediateField.adjoin K S = ⊤)
    (s : Finset F) :
    ∃ E₀ : Num, NumberField E₀ ∧
      ∀ᶠ P : Place F in cofinite, ∀ E ≥ E₀, (∀ x ∈ S, P.res x ∈ E) → ∀ x ∈ s, P.res x ∈ E := by
  classical
  have hev : ∀ᶠ a : Finset K × Place F in atTop ×ˢ cofinite, ∀ x ∈ s, ∀ E : Num,
      (∀ y ∈ a.1, y ∈ E) → (∀ y ∈ S, a.2.res y ∈ E) → a.2.res x ∈ E :=
    s.eventually_all.mpr fun x _ => res_mem_aux S hS x
  obtain ⟨t, ht⟩ := hev.curry.exists
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (t : Set K)) :=
    IntermediateField.finiteDimensional_adjoin (fun _ _ => Algebra.IsIntegral.isIntegral _)
  refine ⟨_, NumberField.of_module_finite ℚ (IntermediateField.adjoin ℚ (t : Set K)), ?_⟩
  filter_upwards [ht] with P ht E hE h x hx
  exact ht x hx E (fun y hy => hE (IntermediateField.subset_adjoin _ _ hy)) h

end OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight
