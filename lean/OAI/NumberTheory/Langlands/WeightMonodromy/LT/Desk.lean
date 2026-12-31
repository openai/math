module

public import OAI.ArithmeticGeometry.Langlands.WeilHeightFacts.WeilHeightAPI
public import OAI.ArithmeticGeometry.Langlands.PEmbedding
public import OAI.NumberTheory.Langlands.WeightMonodromy.Rows.Rep
public import OAI.NumberTheory.Langlands.FrobeniusFunction.Translates
public import OAI.NumberTheory.Langlands.LField.Basic
public import OAI.ArithmeticGeometry.Langlands.Codec.Digits
import OAI.ArithmeticGeometry.Langlands.Packing
import OAI.NumberTheory.Langlands.WeightMonodromy.Rows.Translate
import OAI.NumberTheory.Langlands.RowsNormalize
import OAI.NumberTheory.Langlands.FRep.ScalarBasic
import OAI.NumberTheory.Langlands.FRep.Basic
import OAI.NumberTheory.Langlands.TranslatesBasic
import OAI.ArithmeticGeometry.Langlands.PEmbeddingSurjective

/-!
# A desk for work over a local coefficient field

Normalize any Frobenius function of finite translate rank; arithmetic
values and integrality transport.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT

open ArithmeticGeometry.Langlands

open Filter

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  (f : AbsGal F → QpBar p) (σ : AlgClosure ℚ →+* QpBar p) (E : LField)

structure Desk where
  K : Type
  [norm : NontriviallyNormedField K]
  [loc : LocalFld K]
  [ultra : IsUltrametricDist K]
  j : K →+* QpBar p
  iso : Isometry j
  c : Codec E K
  apply (x) : j (c.emb x) = σ (E.emb x)
  R : Rows (AbsGal F) K
  γ : E
  nz : γ ≠ 0
  coeff (g) : j (R.coeff g) = σ (E.emb γ) * f g
  integral (g x m) : f g = σ (E.emb x) → IsIntegral ℤ ((m:ℕ) * x) →
    IsIntegral ℤ (m * (γ * x))

attribute [instance] Desk.norm Desk.loc Desk.ultra

variable {f}

theorem eventually_desk (hf : FrobeniusFunction f) (hn : f ≠ 0) :
    ∀ᶠ E in atTop, Nonempty (Desk f σ E) := by
  filter_upwards [Rows.eventually_translate σ hf.finite hf.continuous hf.central hn]
    with E prep
  have sur : Function.Surjective (pEmbeddingRes (F := E) (p := p)) := pEmbeddingRes_surjective
  obtain ⟨⟨v, τ⟩, hτ⟩ := sur (σ.comp E.emb)
  obtain ⟨z, hz, h⟩ := prep v τ hτ
  obtain ⟨γ, eq, away⟩ := FinPlace.exists_abv_one hz
  have nz : γ ≠ 0 := fun hn => (norm_ne_zero_iff.mpr hz) (by rw [← eq, hn, map_zero])
  rw [← Place.norm_algebraMap] at eq
  obtain ⟨R, coeff⟩ := h _ eq
  obtain ⟨c, emb⟩ := Codec.exists_codec (algebraMap E v.Comp) v.toPlace.denseRange
  have apply x : τ.val (algebraMap E v.Comp x) = σ (E.emb x) := DFunLike.congr_fun hτ x
  refine ⟨{
    K := v.Comp
    j := τ.val
    iso := τ.property
    c := c
    apply x := by rw [emb, apply]
    R := R
    γ := γ
    nz := nz
    coeff g := by rw [coeff, apply]
    integral := ?_ }⟩
  intro g x m hx hi
  rw [mul_left_comm]
  apply away.mul_integral hi
  rintro v (rfl : _ = _)
  have e : algebraMap E _ (γ*x) = R.coeff g := by
    apply τ.val.injective
    rw [map_mul, map_mul, coeff, hx, apply x]
  rw [← Place.norm_algebraMap, mul_left_comm, map_mul, map_natCast, e, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one ..)).trans (R.norm_coeff_le _)

namespace Desk

variable {σ E} (d : Desk f σ E)

omit [NumberField F] in
lemma local_eq {g : AbsGal F} {x} (hx : f g = σ (E.emb x)) :
    d.R.coeff g = d.c.emb (d.γ * x) := by
  apply d.j.injective
  rw [d.coeff, hx, map_mul, map_mul, d.apply, d.apply]

lemma rank (hf : FrobeniusFunction f) :
    Fintype.card d.R.ι = Module.finrank (QpBar p) (translateSpan f) := by
  have h := d.R.map_iso_translateRep d.j hf.finite
    ((map_ne_zero σ).mpr ((map_ne_zero E.emb).mpr d.nz)) d.coeff
  refine Eq.trans ?_ h.dim
  rw [FRep.dim_map]
  exact (Module.finrank_fintype_fun_eq_card ..).symm

omit [NumberField F] in
lemma ker (x : AbsGal F) (h : ∀ g, f (g*x) = f g) : d.R.act x = 1 := by
  refine d.R.row_ext (fun g => ?_)
  rw [d.R.act_row, Module.End.one_apply]
  apply d.R.gram.injective
  funext i
  have q a : d.R.gram (d.R.row a) i = d.R.coeff (d.R.frame i * a) := by
    simpa only [Rows.col, inv_inv] using d.R.col_apply a⁻¹ i
  rw [q, q, ← mul_assoc, d.R.coeff_comm (_*_) g, d.R.coeff_comm _ g, ← mul_assoc]
  apply d.j.injective
  rw [d.coeff, d.coeff, h]

lemma finite (hf : FrobeniusFunction f) : d.R.rep.FinitelyRamified :=
  hf.invariant.mono (fun _ h i hi => d.ker _ (h i hi))

omit [NumberField F]

lemma preserve {g : AbsGal F} {x} (hx : f g = σ (E.emb x))
    (m : ℕ) (h : IsIntegral ℤ (m * f g)) :
    IsIntegral ℤ (m * (d.γ * x)) := by
  apply d.integral _ _ _ hx
  apply (isIntegral_algHom_iff (σ.comp E.emb).toIntAlgHom
    (σ.comp E.emb).injective).mp
  rw [map_mul, map_natCast]
  rw [hx] at h
  exact h

open Real _root_.NumberField WeilHeightFacts Algebra.IsAlgebraic

private lemma tail (a b C : ℝ) :
    ∃ k : ℕ, ∀ᶠ t : ℝ in atTop, a*(b+t^C) ≤ t^k / 2 := by
  obtain ⟨k, hk⟩ := exists_nat_gt C
  refine ⟨k+1, ?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (2*(|a*b|+|a|))]
    with t ht h
  have pos := one_le_pow₀ (n := k) ht
  have lt : t^C ≤ t^k := by
    simpa using rpow_le_rpow_of_exponent_le ht hk.le
  rw [pow_succ]
  linear_combination (le_abs_self (a*b)) + (t^C) * le_abs_self a
    + |a*b| * pos + |a| * lt + (t^k / 2) * h

/-- Polynomial bounds after scaling. -/
lemma poly [WeilHeightFacts] (C : ℝ) :
    ∃ k : ℕ, ∀ᶠ t : ℝ in atTop, ∀ (g : AbsGal F) (x : E),
      f g = σ (E.emb x) → weilHeight (f g) ≤ t^C →
      house (d.γ * x) ≤ exp (t^k / 2) ∧
      ∃ m : ℕ, 0 < m ∧ log m ≤ t^k / 2 ∧ IsIntegral ℤ (m * (d.γ * x)) := by
  obtain ⟨k, h⟩ := tail (Module.finrank ℚ E) (weilHeight d.γ) C
  refine ⟨k, ?_⟩
  filter_upwards [h] with t ht g x e low
  rw [e, weilHeight_map, weilHeight_map] at low
  have lim : Module.finrank ℚ E * weilHeight (d.γ * x) ≤ t^k / 2 :=
    (mul_le_mul_of_nonneg_left
      ((weilHeight_mul_le (isAlgebraic _) (isAlgebraic _)).trans
        (add_le_add le_rfl low)) (by positivity)).trans ht
  obtain ⟨m, pos, mle, int⟩ := weilHeight_denom (isAlgebraic (d.γ * x))
  refine ⟨(house_le_weilHeight _).trans (exp_le_exp.mpr lim), m, pos, ?_, int⟩
  refine ((log_le_iff_le_exp (by positivity)).mpr mle).trans
    ((mul_le_mul_of_nonneg_right ?_ (weilHeight_nonneg _)).trans lim)
  exact_mod_cast minpoly.natDegree_le _

end Desk
end OAI.NumberTheory.Langlands.WeightMonodromy.LT
