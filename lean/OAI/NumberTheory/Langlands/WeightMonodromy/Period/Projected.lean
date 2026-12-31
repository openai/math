module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Cut
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Tests
public import OAI.NumberTheory.Langlands.QpBar
public import OAI.NumberTheory.Langlands.NormOnAlgebraicClosure
public import OAI.NumberTheory.Langlands.WDSize
import OAI.NumberTheory.Langlands.WeightMonodromy.Period.PowerRelation
import OAI.NumberTheory.Langlands.WeightMonodromy.Period.CodecTest.Recurrence
import OAI.NumberTheory.Langlands.CoefficientIntegral
import OAI.ArithmeticGeometry.Langlands.ExpEstimates
import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Scaled

/-!
# Projected presentations

Relate static probes on sheets to endomorphisms of the coinvariants.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open Module Matrix

namespace CodecTest

open ArithmeticGeometry.Langlands

variable {E : Type} [Field E] [NumberField E]
variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {c : Codec E K}

private lemma high_bound {ι : Type} [Fintype ι] {p r : ℕ} [Fact p.Prime]
    {σ : E →+* QpBar p} {x : ℕ → ι → E} {β : QpBar p} {e : ι → ℕ}
    (h : ∀ i, Sharp c r (x · i)) (hp : Powers σ x β e) :
    IsIntegral ℤ β ∧ AllNormLe β (((resChar K).val : ℝ) ^ r) := by
  constructor
  · apply isIntegral_of_padic_le_one hp.algebraic
    intro q _ τ
    refine eigenvalue_bound _ zero_lt_one h _ _ (hp.map τ) (fun a j H hc => ?_)
    rw [one_pow, mul_one]
    apply hc.finite
    · exact fun x => norm_le_one_of_integer (IsIntegral.map (τ.comp σ).toIntAlgHom x.2)
    · intro n hn
      rw [← map_natCast (algebraMap ℚ_[q] (QpBar q)), norm_algebraMap',
        mul_comm, ← inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hn)), ← norm_inv]
      exact norm_padic_inv_natCast_le q n
  · obtain ⟨b, rfl, σ', hb⟩ := hp.restrict
    have : Algebra.IsAlgebraic ℚ (algebraicClosure ℚ (QpBar p)) :=
      algebraicClosure.isAlgebraic ℚ (QpBar p)
    have hpos : 0 < ((resChar K).val : ℝ) := by exact_mod_cast (resChar K).prop.pos
    apply (allNormLe_map_iff (algebraicClosure ℚ (QpBar p)).val).mpr
    exact allNormLe_iff.mpr fun τ =>
      eigenvalue_bound _ (pow_pos hpos r) h _ _ (hb.map τ) (fun _ _ _ hc => hc.arch _)

end CodecTest

section

variable {E G : Type} [Field E] [NumberField E] [Group G] [TopologicalSpace G]
  {d : ℕ} {k : Type} [NormedField k]
  {V Y : Type} [AddCommGroup V] [Module k V] [AddCommGroup Y] [Module k Y]

structure Projected (S : Sheet E G d) (j : S.K →+* k) (b : Basis (Fin d) k V)
    (π : V →ₗ[k] Y) (F : End k V) (L : End k Y) : Prop extends Display b π S.co where
  φ : (j.comp S.ι).mapMatrix S.Φ = LinearMap.toMatrix b b F
  step (x) : π (F x) = L (π x)

namespace Projected

variable {S : Sheet E G d} {j : S.K →+* k} {b : Basis (Fin d) k V}
    {π : V →ₗ[k] Y} {F : End k V} {L : End k Y} (h : Projected S j b π F L)
include h

lemma power (n : ℕ) :
    (j.comp S.ι).mapMatrix (S.power n) =
      LinearMap.toMatrix b b ((cut b S.co).comp (F ^ n)) := by
  rw [Sheet.power, map_mul, mapMatrix_proj, map_pow, h.φ, LinearMap.toMatrix_comp b b b,
    cut_matrix, LinearMap.toMatrix_pow]

lemma pow_step (n : ℕ) (x) : π ((F ^ n) x) = (L ^ n) (π x) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', pow_succ', End.mul_apply, End.mul_apply, h.step, ih]

variable {ι : Type} [Fintype ι]

lemma linearCombination (v : ι → S.O) (w : ι → k) (e : ι → ℕ)
    (he : ∀ i, (j.comp S.ι) (v i) = w i) :
    (j.comp S.ι).mapMatrix (∑ i, v i • S.power (e i)) =
      LinearMap.toMatrix b b ((cut b S.co).comp (∑ i, w i • F ^ e i)) := by
  rw [map_sum, show (cut b S.co).comp _ = ∑ i, (cut b S.co).comp (w i • F ^ e i)
    from Finset.mul_sum .., map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [LinearMap.comp_smul, map_smul _ (w i), ← h.power, ← he]
  ext
  exact map_mul (j.comp S.ι) (v i) _

lemma sum_step (w : ι → k) (e : ι → ℕ) (x) :
    π ((∑ i, w i • F ^ e i) x) = (∑ i, w i • L ^ e i) (π x) := by
  simp only [LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_smul, h.pow_step]

lemma power_relation (v : ι → S.O) (w : ι → k) (e : ι → ℕ)
    (he : ∀ i, (j.comp S.ι) (v i) = w i)
    {n} (hr : S.power n = ∑ i, v i • S.power (e i)) (y) :
    (L ^ n) y = (∑ i, w i • L ^ e i) y := by
  have := congrArg (j.comp S.ι).mapMatrix hr
  rw [h.power, h.linearCombination _ _ _ he] at this
  obtain ⟨x, rfl⟩ := h.onto y
  rw [← h.pow_step, ← h.sum_step, ← h.cut_eq]
  exact DFunLike.congr_fun ((LinearMap.toMatrix _ _).injective this) x

lemma eigen_power (v : ι → S.O) (w : ι → k) (e : ι → ℕ)
    (he : ∀ i, (j.comp S.ι) (v i) = w i)
    {n} (hr : S.power n = ∑ i, v i • S.power (e i))
    {β : k} {y} (hy : L y = β • y) (hy₀ : y ≠ 0) :
    β ^ n = ∑ i, w i * β ^ e i := by
  have hp (n : ℕ) : (L ^ n) y = β ^ n • y := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', End.mul_apply, ih, map_smul, hy, smul_smul, pow_succ]
  apply smul_left_injective k hy₀
  dsimp only
  rw [← hp, h.power_relation v w e he hr]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, hp, smul_smul, Finset.sum_smul]

open _root_.NumberField

lemma tally [FiniteDimensional k Y] {m : ℕ} (v : Fin m → 𝓞 E) (w : Fin m → k)
    (he : ∀ i, j (S.codec.emb (v i)) = w i)
    (R : End k Y) (hR : ∑ i, w i • L ^ i.val = R)
    {s} (hs : Adapted b (Submodule.comap π (LinearMap.range R)) s) :
    ∃ I ⊆ S.co, S.Fills (S.combine v) I ∧
      I.card = finrank k (LinearMap.range R) ∧
      (S.co \ I).card = finrank k (LinearMap.ker R) := by
  let T := ∑ i, w i • F ^ i.val
  have hT (x) : π (T x) = R (π x) := by
    rw [← hR]
    exact h.sum_step _ _ _
  refine ⟨s ∩ S.co, Finset.inter_subset_right, ?_, (h.rank hT hs).symm, ?_⟩
  · exact fills_of_matrix S j
      (h.linearCombination _ w _ he) (h.adapted hT hs)
  · rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, ← h.rank hT hs,
      ← h.finrank_eq, ← R.finrank_range_add_finrank_ker, Nat.add_sub_cancel_left]

end Projected

end

/-- Power estimate on coinvariants from power tests. -/
lemma projected_bound {P : Spread} {p : ℕ} [Fact p.Prime]
    {j : P.first.K →+* QpBar p}
    {V Y : Type} [AddCommGroup V] [Module (QpBar p) V] [AddCommGroup Y] [Module (QpBar p) Y]
    {b : Basis (Fin P.d) (QpBar p) V}
    {π : V →ₗ[QpBar p] Y} {F : End (QpBar p) V} {L : End (QpBar p) Y}
    (hp : ∀ T : PowerTest P, T.Outcome) (h : Projected (k := QpBar p) P.first j b π F L)
    {β : QpBar p} {y} (hy : L y = β • y) (hy₀ : y ≠ 0) :
    IsIntegral ℤ β ∧ AllNormLe β ((P.Q : ℝ) ^ P.α) := by
  obtain ⟨t, ht⟩ := power_relation hp
  obtain ⟨x, hx, hsharp⟩ := CodecTest.sharp_of_step _ _ t.step ht
  rw [Spread.Q, P.q_eq, Nat.cast_pow, ← pow_mul, ← P.first_ell]
  apply CodecTest.high_bound hsharp (σ := j.comp P.first.codec.emb) (e := t.e)
  intro n
  refine h.eigen_power _ _ _ (fun i => ?_) (t.relation n) hy hy₀
  rw [RingHom.comp_apply, RingHom.comp_apply, hx]
  rfl

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
