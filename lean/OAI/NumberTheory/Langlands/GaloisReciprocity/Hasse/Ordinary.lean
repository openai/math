module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.Constant
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.Statements
import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.Evaluates.EulerProduct
import OAI.NumberTheory.Langlands.HasseProof
import OAI.NumberTheory.Langlands.EulerData.Algebra
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# The finite part and ordinary zeta of a smooth proper model
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse

open _root_.NumberField AlgebraicGeometry.Langlands.EtaleTheory
section

variable {F E : Type} [Field F] [NumberField F] [Field E]
  [Cohomology] [FiniteDimensionality] [PeriodRings] [LocalWDData]
  {p : ℕ} [Fact p.Prime]

namespace System

variable (L : System F E) (σ : E →+* ℂ) (d : ℕ) (ι : QpBar p ≃+* ℂ)

def finitePart : MerUnits :=
  ∏ m ∈ Finset.range (2*d+1), (L.data σ m ι).L ^ ((-1 : ℤ)^m)

end System

namespace Constant

variable (X : Var F) (Y : Var (𝓞 F)) (d : ℕ) (ι : QpBar p ≃+* ℂ)

def factor (s : ℂ) (c : Σ v, Points Y v) : ℂ :=
  (1 - ((c.1.q : ℂ)^(-s))^c.2.2.degree)⁻¹

/-- The finite part is the ordinary zeta function of Y, via absolute convergence
of the Euler product over the closed points of all fibers for re(s) > d + 1. -/
def Zeta : Prop :=
  ∀ s : ℂ, (d:ℝ) + 1 < s.re →
    let Z := (coeff X).system.finitePart inc d ι
    Z.ord s = 0 ∧ HasProd (factor Y s) (Z s) ∧ Summable (fun c => ‖factor Y s c - 1‖)

end Constant

namespace System

variable {L : System F E} {σ : E →+* ℂ} {d : ℕ} {ι : QpBar p ≃+* ℂ}

open _root_.Filter

private lemma factors (h : ∀ m, L.HasseWeil σ m ι)
    {s : ℂ} (hs : (d:ℝ) + 1 < s.re) :
    (L.finitePart σ d ι).ord s = 0 ∧
    ∃ f : FinPlace F → ℂ, HasProd f (L.finitePart σ d ι s) ∧
      ∀ v, Evaluates ((v.q : ℂ)^(-s))
        (localZeta d (fun m => L.poly σ m ι v)) (f v) := by
  have le (m) (hm : m ∈ Finset.range (2*d+1)) : 1 + (m:ℝ)/2 < s.re := by
    have : (m:ℝ) ≤ 2*d := by exact_mod_cast (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
    linarith
  have g m hm := (h m).product s (le m hm)
  have ord m (hm : m ∈ Finset.range (2*d+1)) :
      ((L.data σ m ι).L ^ ((-1 : ℤ)^m)).ord s = 0 := by
    rw [MerUnits.ord_zpow, (g m hm).1, mul_zero]
  unfold finitePart
  rw [MerUnits.ord_prod, MerUnits.prod_apply (fun m hm => (ord m hm).ge)]
  refine ⟨Finset.sum_eq_zero ord,
    fun v => ∏ m ∈ Finset.range (2*d+1), L.localValue σ m ι s v ^ ((-1 : ℤ)^m), ?_, ?_⟩
  · unfold HasProd
    simp_rw [Finset.prod_comm (s := _) (t := Finset.range _), MerUnits.zpow_apply, Finset.prod_zpow]
    apply tendsto_finsetProd
    intro m hm
    exact Tendsto.zpow₀ (g m hm).2.2 _ (.inl ((MerUnits.ord_eq_zero_iff ..).mp (g m hm).1))
  · intro v
    apply Evaluates.prod
    intro m hm
    rw [localValue]
    dsimp only
    split
    next he =>
      rw [he.neg_one_pow, zpow_one, poly_roots]
      refine Evaluates.inv_polynomial (x := (v.q:ℂ)^(-s)) ((L.data σ m ι).roots v) ?_
      intro a ha
      have cp : 0 < (v.q:ℝ) := by exact_mod_cast v.q_pos
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos v.q_pos, Complex.neg_re,
        Real.rpow_neg cp.le, ← div_eq_mul_inv, div_lt_one (by positivity)]
      refine (h m).growth.norm_lt ?_ v a ha
      push_cast; linarith [le m hm]
    next he =>
      rw [(Nat.not_even_iff_odd.mp he).neg_one_pow, zpow_neg_one, inv_inv]
      exact Evaluates.polynomial _

end System

end

namespace Constant

open _root_.Filter

private theorem bound {ι : Type*} (a : ι → ℝ) (ha : 0 ≤ a)
    {f : ι → ℂ} {x} (h : HasProd f x)
    (hle : ∀ i, 1 + a i ≤ ‖f i‖) :
    Summable a ∧ 1 + ∑' i, a i ≤ ‖x‖ := by
  classical
  have b (s : Finset ι) : 1 + ∑ i ∈ s, a i ≤ ∏ i ∈ s, ‖f i‖ := by
    induction s using Finset.induction with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      have p : 0 ≤ a i := ha i
      have q : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg (fun j _ => ha j)
      refine le_trans ?_ (mul_le_mul (hle i) ih (by linarith) (norm_nonneg _))
      nlinarith
  have k (s : Finset ι) : ∑ i ∈ s, a i ≤ ‖x‖ - 1 := by
    rw [le_sub_iff_add_le']
    apply ge_of_tendsto h.norm
    filter_upwards [eventually_ge_atTop s] with t ht
    exact le_trans (add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg ht (fun i _ _ => ha i)) _) (b t)
  have sum := summable_of_sum_le ha k
  refine ⟨sum, ?_⟩
  rw [← le_sub_iff_add_le']
  exact le_of_tendsto sum.hasSum (.of_forall k)

private theorem flatten {ι : Type*} {α : ι → Type*} {f g : (Σ i, α i) → ℂ}
    {x y} (hf : ∃ F, HasProd F x ∧ ∀ i, HasProd (fun z => f ⟨i,z⟩) (F i))
    (hg : ∃ G, HasProd G y ∧ ∀ i, HasProd (fun z => g ⟨i,z⟩) (G i))
    (h : ∀ t, 1 + ‖f t - 1‖ ≤ ‖g t‖) :
    HasProd f x ∧ Summable (fun t => ‖f t - 1‖) := by
  obtain ⟨F,hF,hf⟩ := hf
  obtain ⟨G,hG,hg⟩ := hg
  have s : Summable (fun t => ‖f t - 1‖) := by
    have k i := bound _ (fun z => norm_nonneg (f ⟨i,z⟩ - 1)) (hg i) (fun z => h _)
    exact (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨fun i => (k i).1,
      (bound _ (fun _ => tsum_nonneg (fun _ => norm_nonneg _)) hG (fun i => (k i).2)).1⟩
  refine ⟨hF.sigma_of_hasProd hf ?_, s⟩
  simpa using multipliable_one_add_of_summable s

private theorem ratio (z : ℂ) (hz : ‖z‖ < 1) :
    1 + ‖(1 - z)⁻¹ - 1‖ ≤ ‖(1 - (‖z‖:ℂ))⁻¹‖ := by
  have h : 1 - ‖z‖ ≤ ‖1 - z‖ := by simpa using norm_sub_norm_le (1:ℂ) z
  have n : 0 < 1 - ‖z‖ := by linarith
  have p := norm_ne_zero_iff.mp (n.trans_le h).ne'
  rw [show (1 - z)⁻¹ - 1 = z / (1-z) by field_simp; ring, norm_div,
    norm_inv, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_of_nonneg n.le]
  calc
    _ ≤ 1 + ‖z‖/(1 - ‖z‖) := by norm_cast; gcongr
    _ = _ := by field_simp; ring

variable {F : Type} [Field F] [NumberField F]
  {X : Var F} {Y : Var (𝓞 F)} {d : ℕ}

private theorem le {s : ℂ} (hs : 0 < s.re) (c : Σ v, Points Y v) :
    1 + ‖factor Y s c - 1‖ ≤ ‖factor Y s.re c‖ := by
  have r : ‖((c.1.q:ℂ)^(-s)) ^ c.2.2.degree‖ < 1 := by
    rw [norm_pow, Complex.norm_natCast_cpow_of_pos c.1.q_pos, Complex.neg_re]
    exact pow_lt_one₀ (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast c.1.one_lt_q) (neg_lt_zero.mpr hs))
      c.2.2.pos.ne'
  unfold factor
  refine (ratio _ r).trans ?_
  rw [norm_pow, Complex.norm_natCast_cpow_of_pos c.1.q_pos, Complex.neg_re,
    Complex.ofReal_pow, Complex.ofReal_cpow (by positivity)]
  push_cast
  exact le_rfl

theorem ordinary [Cohomology] [FiniteDimensionality] [PeriodRings] [LocalWDData]
    {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ}
    (hw : ∀ m, (coeff X).system.HasseWeil inc m ι)
    (hz : (coeff X).ZetaClaim inc d ι)
    (b : Y.BaseOver (algebraMap (𝓞 F) F) X) :
    Zeta X Y d ι := by
  intro s hs Z
  have h (t : ℂ) (ht : (d:ℝ) + 1 < t.re) :
      ∃ f, HasProd f (Z t) ∧ ∀ v, HasProd (fun c => factor Y t ⟨v,c⟩) (f v) := by
    obtain ⟨f,hf,e⟩ := (System.factors hw ht).2
    refine ⟨f,hf,fun v => Evaluates.eulerProduct (x := (v.q:ℂ)^(-t))
      (fun c : Points Y v => c.2.degree) (fun c => c.2.pos) (e v) (fun n => ?_)⟩
    simpa only [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X]
      using formal X Y v b hz.good n
  exact ⟨(System.factors hw hs).1,
    flatten (f := factor Y s) (g := factor Y s.re) (h s hs) (h s.re hs) (le (by linarith))⟩

end Constant
end OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse
