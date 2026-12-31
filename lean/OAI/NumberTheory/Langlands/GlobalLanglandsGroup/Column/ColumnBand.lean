module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Column
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Column.ColumnScale
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Dirichlet
public import OAI.NumberTheory.Langlands.AdeleMeasurableSpace
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.TorusMean

/-!
# Column bound in split bands

For `g = split(x) h` in a chosen band `x ≈ -(r+1)i`, control one Fourier coefficient by
integrating samples at `g * (D(ri)/k) z` over bounded z, k ≤ N^i.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Column

open MGL _root_.MeasureTheory Topology Multiplicative
open scoped ENNReal Pointwise

variable {n : ℕ} {F : Type} [Field F] [NumberField F]

local notation "G" => MGL n (Adele F)
local notation "S" x:max => split n F (ofAdd x)
local notation "A" => Fin n → Adele F

/-- Condition on constants K and N for the column bound. -/
def Good (ψ : AddCharacter (Adele F)) (C : Set G) (K : Set A) (N : ℕ) : Prop :=
  Dirichlet.Cover K (col (S (-1))) N ∧
    ∀ h ∈ C, ∀ x ∈ Set.Icc (-1 : ℝ) 0, ∀ t, ∃ z ∈ K,
      ∀ a, row ψ a (col (S x * h) z) = row ψ a t

lemma exists_good {ψ : AddCharacter (Adele F)} (hψ : ψ.IsGlobal)
    (hF : CoverInput F) {C : Set G} (hC : IsCompact C) :
    ∃ K : Set A, IsCompact K ∧ K ∈ 𝓝 (0 : A) ∧ ∃ N ≥ 2, Good ψ C K N := by
  have hc : IsCompact ((fun x ↦ S x) '' Set.Icc (-1 : ℝ) 0) :=
    isCompact_Icc.image continuous_split
  obtain ⟨K, hK, h0, h⟩ := column_uniform ψ hψ hF (hc.mul hC)
  obtain ⟨N, hN, hc'⟩ := Dirichlet.exists_cover hK (col_nhds (S (-1)) h0)
  exact ⟨K, hK, h0, N, hN, hc', fun g hg x hx ↦ h _ (Set.mul_mem_mul ⟨x, hx, rfl⟩ hg)⟩

/-- Sample at scalar times z. -/
def sample (t : ℝ) (k : ℕ) : A →+ A where
  toFun z := (scale n F t k).val • z
  map_add' := smul_add _
  map_zero' := smul_zero _

lemma continuous_sample (t : ℝ) (k : ℕ) : Continuous (sample t k : A →+ A) :=
  continuous_id'.const_smul (scale n F t k).val

lemma nsmul_sample (t : ℝ) {k : ℕ} (hk : 0 < k) (z : A) :
    k • sample t k z = col (S t) z := by
  change k • (scale n F t k).val • z = _
  rw [← Nat.cast_smul_eq_nsmul (R := Adele F), smul_smul, nat_mul_scale n F t hk]
  funext j
  exact (Matrix.mulVec_diagonal (fun _ ↦ (D n F t).val) z j).symm

lemma nsmul_col_sample (i : ℕ) (x t : ℝ) (h : G) {k : ℕ} (hk : 0 < k) (z : A) :
    k • col (S x * h) (sample t k z) =
      col (S (x+t+i) * h) ((col (S (-1)))^[i] z) := by
  have he (a b : Multiplicative ℝ) :
      split n F a * h * split n F b = split n F (a*b) * h := by
    rw [map_mul, mul_assoc, mul_assoc, (split_commute b h).eq]
  have he' : ofAdd (x+t+i) * ofAdd (-1 : ℝ) ^ i = ofAdd x * ofAdd t := by
    rw [← ofAdd_nsmul, ← ofAdd_add, ← ofAdd_add, nsmul_eq_mul, mul_neg_one, add_neg_cancel_right]
  rw [← map_nsmul, nsmul_sample _ hk, col_iterate, ← col_mul, ← col_mul,
    ← map_pow, he, he, he']

lemma Good.bound {ψ : AddCharacter (Adele F)} {C : Set G} {K : Set A} {N : ℕ}
    (h : Good ψ C K N) (hψ : ψ.IsGlobal) (hK : IsCompact K)
    (μ : Measure A) [μ.IsAddLeftInvariant] [SFinite μ] (r : ℝ)
    {i : ℕ} {x : ℝ} (hx : x ∈ Set.Icc (-(r+1)*i-1) (-(r+1)*i))
    {g : G} (hg : g ∈ C) {ι : Type} [Countable ι] [DecidableEq (Fin n → F)]
    (c : ι → ℂ) (hc : Summable (fun j ↦ ‖c j‖)) (a : ι → Fin n → F) (y : Fin n → F) :
    μ K * ‖∑' j, if a j = y then c j else 0‖ₑ ^ 2 ≤
      ∑ k ∈ Finset.Icc 1 (N^i), ∫⁻ z in K-K-K+K,
        ‖∑' j, c j * (row ψ (a j) (col (S x * g) (sample (r*i) k z)) : ℂ)‖ₑ ^ 2 ∂μ := by
  have := countable_numberField F
  have hx' : x+r*i+i ∈ Set.Icc (-1 : ℝ) 0 :=
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  exact TorusMean.coeff_le_sum (row ψ) μ h.1 hK i _ (continuous_col _)
    (h.2 g hg _ hx') (inj ψ hψ) (div ψ)
    (fun k ↦ (col (S x * g)).comp (sample _ k))
    (fun k _ ↦ (continuous_col _).comp (continuous_sample _ k))
    (fun k hk ↦ nsmul_col_sample i x _ g (Finset.mem_Icc.mp hk).1) c hc a y

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Column
