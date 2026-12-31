module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Zeros
public import OAI.NumberTheory.Langlands.Params
public import OAI.NumberTheory.Langlands.ParamFamily.Basic
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LLCAPI
public import OAI.NumberTheory.Langlands.ProductAPI
import OAI.NumberTheory.Langlands.Param.EulerRoots
import OAI.NumberTheory.Langlands.Param.Correction
import OAI.NumberTheory.Langlands.ArchFactors
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Isobar.ParamsBasic

/-!
# Product formulas on the actual parameter side

Side lemma for verifying the isobar pair completion (`ze:isobars` etc.)
also in terms of local parameters. As in the manuscript, just multiplicativity.
After full LLC. No through-rank claim.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

open _root_.Filter _root_.NumberField

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F]

@[expose] public section

/-- Local epsilon of parameters at the standard character. -/
def standardEpsilon (P : ParamFamily.Actual F) : Place F → MerUnits
  | .finite v => parameterEpsilon (stdCharacter v.Comp) (P.finite v)
  | .infinite v => MerUnits.const (P.infinite v).archEps

/-- Exact reading of Euler data and root number via local parameters.
The conductor uses additive characters of conductor zero
(existence: `RS.ProductTheorem.exists_zero_conductor`). -/
structure ParameterFactors (P : ParamFamily.Actual F) (D : EulerData F) (ε : ℂˣ) :
    Prop where
  roots (v) : D.roots v = (P.finite v).eulerRoots
  shifts (v) : D.arch v = (P.infinite v).shifts
  conductor : ∃ a : FinPlace F → ℤ,
    (∀ᶠ v in Filter.cofinite, a v = 0) ∧
    D.conductor = |(discr F : ℝ)| ^ P.dim * ∏ᶠ v, (v.q : ℝ) ^ a v ∧
    ∀ v (ψ : AddCharacter v.Comp), ψ ≠ 1 → ψ.conductor = 0 →
      let e := parameterEpsilon ψ (P.finite v)
      ∀ s, e s ≠ 0 ∧ e s = e (1/2) * (v.q : ℂ) ^ (-(a v : ℂ) * (s - 1/2))
  nonzero (v s) : standardEpsilon P v s ≠ 0
  cofinite : ∀ᶠ v in Filter.cofinite, standardEpsilon P v = 1
  product (s : ℂ) :
    (∏ᶠ v, standardEpsilon P v s) = (ε : ℂ) * (D.conductor : ℂ) ^ (-(s - 1/2))

end

namespace ParameterFactors

private theorem cusp [LocalReciprocityGL] (rs : RS.ProductTheorem F)
    {n m : ℕ} [NeZero n] [NeZero m] (π : UCusp F n) (τ : UCusp F m) :
    ParameterFactors (π.params * τ.params) (π.pair τ) (π.pairRootNumber τ) := by
  have law := rs.product π τ
  have eps (v) : standardEpsilon (π.params * τ.params) v =
      RS.pairEpsilon (π.loc v) (τ.loc v) := by
    cases v with
    | finite v =>
      rw [RS.pairEpsilon_nonarch]
      exact LocalReciprocityGL.epsilon (rs.std v) _ _
    | infinite v =>
      rw [RS.pairEpsilon_arch]
      rfl
  refine ⟨?_, fun _ => rfl,
    ⟨_, law.pair.cofinite_conductor, rfl, ?_⟩, ?_, ?_, ?_⟩
  · intro v
    exact ((LocalReciprocityGL.isRec v.Comp).roots _ _).symm
  · intro v ψ hψ hc
    have loc : parameterEpsilon ψ ((π.params * τ.params).finite v) =
        FiniteRS.pairEpsilon ψ (π.loc v).toIrr (τ.loc v).toIrr :=
      LocalReciprocityGL.epsilon hψ _ _
    obtain ⟨hn, eq⟩ := law.conductor v ψ hψ hc
    rw [loc]
    dsimp only
    refine fun s => ⟨?_, eq s⟩
    rw [eq s]
    exact mul_ne_zero hn (Complex.cpow_ne_zero_iff.mpr (.inl
      (Nat.cast_ne_zero.mpr v.q_pos.ne')))
  · intro v s
    obtain ⟨C, pos, eq⟩ := law.pair.norm v
    rw [eps, ← norm_pos_iff, eq]
    exact Real.rpow_pos_of_pos pos _
  · simp_rw [eps]
    exact law.pair.cofinite
  · simp_rw [eps]
    exact law.epsilon

private theorem finite_add [LocalReciprocityGL] (P Q : ParamFamily.Actual F)
    (v : FinPlace F) {ψ : AddCharacter v.Comp} (h : ψ ≠ 1) :
    parameterEpsilon ψ ((P + Q).finite v) =
      parameterEpsilon ψ (P.finite v) * parameterEpsilon ψ (Q.finite v) := by
  unfold parameterEpsilon
  rw [ParamFamily.finite_add, Param.weilPart_add, Param.monodromyCorrection_add,
    ((LocalReciprocityGL.canonical _).isWeilEpsilon h).add]
  exact mul_mul_mul_comm _ _ _ _

variable {P Q : ParamFamily.Actual F} {D E : EulerData F} {ε δ : ℂˣ}

private theorem support (h : ParameterFactors P D ε) (s : ℂ) :
    Function.HasFiniteMulSupport (fun v => standardEpsilon P v s) := by
  change ∀ᶠ v in Filter.cofinite, standardEpsilon P v s = 1
  exact h.cofinite.mono (fun v hv => by rw [hv]; rfl)

private theorem support_q {a : FinPlace F → ℤ} (ha : ∀ᶠ v in Filter.cofinite, a v = 0) :
    Function.HasFiniteMulSupport (fun v => (v.q : ℝ) ^ a v) := by
  change ∀ᶠ v in Filter.cofinite, (v.q : ℝ) ^ a v = 1
  exact ha.mono (fun v hv => by rw [hv, zpow_zero])

variable [LocalReciprocityGL] (rs : RS.ProductTheorem F)
include rs

private theorem eps_add (P Q : ParamFamily.Actual F) (v) :
    standardEpsilon (P + Q) v = standardEpsilon P v * standardEpsilon Q v := by
  cases v with
  | finite v => exact finite_add P Q v (rs.std v)
  | infinite v => simp [standardEpsilon]

private theorem zero : ParameterFactors (0 : ParamFamily.Actual F) 1 1 := by
  have eps (v : Place F) : standardEpsilon 0 v = 1 := by
    simpa using (eps_add rs 0 0 v).symm
  refine ⟨?_, ?_, ⟨fun _ => 0, .of_forall fun _ => rfl, ?_, ?_⟩, ?_, .of_forall eps, ?_⟩
  · simp
  · simp
  · simp
  · intro v ψ h _
    have e : parameterEpsilon ψ ((0 : ParamFamily.Actual F).finite v) = 1 := by
      simpa using (finite_add 0 0 v h).symm
    rw [e]
    simp
  · simp [eps]
  · simp [eps]

private theorem add (h : ParameterFactors P D ε) (i : ParameterFactors Q E δ) :
    ParameterFactors (P + Q) (D * E) (ε * δ) := by
  obtain ⟨a, sa, ca, ea⟩ := h.conductor
  obtain ⟨b, sb, cb, eb⟩ := i.conductor
  have eps (s v) : standardEpsilon (P + Q) v s =
      standardEpsilon P v s * standardEpsilon Q v s := by
    rw [eps_add rs, MerUnits.mul_apply_left (h.nonzero v s)]
  refine ⟨?_, ?_, ⟨fun v => a v + b v, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp [h.roots, i.roots]
  · simp [h.shifts, i.shifts]
  · filter_upwards [sa, sb] with v x y
    rw [x, y, zero_add]
  · have q (v : FinPlace F) :
        (v.q : ℝ) ^ (a v + b v) = (v.q : ℝ) ^ a v * (v.q : ℝ) ^ b v :=
      zpow_add₀ (Nat.cast_ne_zero.mpr v.q_pos.ne') _ _
    simp_rw [q]
    rw [finprod_mul_distrib (support_q sa) (support_q sb), EulerData.conductor_mul,
      ca, cb, ParamFamily.dim_add, pow_add]
    exact mul_mul_mul_comm _ _ _ _
  · intro v ψ hψ hc
    specialize ea v ψ hψ hc
    specialize eb v ψ hψ hc
    rw [finite_add P Q v hψ]
    dsimp only at ea eb ⊢
    intro s
    rw [MerUnits.mul_apply_left (ea s).1, MerUnits.mul_apply_left (ea (1/2)).1]
    refine ⟨mul_ne_zero (ea s).1 (eb s).1, ?_⟩
    rw [Int.cast_add, neg_add, add_mul, Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr v.q_pos.ne'),
      (ea s).2, (eb s).2]
    exact mul_mul_mul_comm _ _ _ _
  · intro v s
    rw [eps]
    exact mul_ne_zero (h.nonzero v s) (i.nonzero v s)
  · filter_upwards [h.cofinite, i.cofinite] with v x y
    rw [eps_add rs, x, y, one_mul]
  · intro s
    simp_rw [eps]
    rw [finprod_mul_distrib (h.support s) (i.support s), h.product, i.product,
      Units.val_mul, EulerData.conductor_mul, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg D.conductor_pos.le E.conductor_pos.le]
    exact mul_mul_mul_comm _ _ _ _

private theorem multiset {A : Type} (s : Multiset A)
    {p : A → ParamFamily.Actual F} {d : A → EulerData F} {e : A → ℂˣ}
    (h : ∀ a, ParameterFactors (p a) (d a) (e a)) :
    ParameterFactors (s.map p).sum (s.map d).prod (s.map e).prod := by
  induction s using Multiset.induction_on with
  | empty => simpa using zero rs
  | cons a s ih => simpa using add rs (h a) ih

end ParameterFactors

namespace Isobar

private theorem params_sum_repr (I : Isobar F) :
    I.params = (I.map fun p => p.cusp.params).sum := by
  induction I using Multiset.induction_on with
  | empty => simp
  | cons p I ih => simp [ih]

/-- Isobar pair Euler data and root number via local parameters.
Apply with `Closure.finiteLLC` and `Closure.rankin_product F`. -/
public theorem parameterFactors (I J : Isobar F) [LocalReciprocityGL] (rs : RS.ProductTheorem F) :
    ParameterFactors (I.params * J.params) (I.pair J) (I.pairRootNumber J) := by
  rw [params_sum_repr, params_sum_repr, ← Multiset.sum_map_mul_right]
  unfold pair pairRootNumber
  refine ParameterFactors.multiset rs I (fun p => ?_)
  rw [← Multiset.sum_map_mul_left]
  exact ParameterFactors.multiset rs J (fun q => ParameterFactors.cusp rs p.cusp q.cusp)

end Isobar

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
