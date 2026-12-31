module

public import OAI.RepresentationTheory.Langlands.Mirabolic.EmbeddingAPI


/-!
# Detection of induced densities by test functions
-/

@[expose] public section
noncomputable section

namespace OAI.RepresentationTheory.Langlands.Mirabolic

open NumberTheory.Langlands
open MGL BZ

variable {K : Type} [NontriviallyNormedField K] {n m a b c : ℕ} {ψ : AddCharacter K}

open _root_.MeasureTheory Filter
open scoped ComplexConjugate ENNReal ComplexOrder

variable [LocalFld K] [IsUltrametricDist K]

namespace Formula

variable [MeasurableSpace K]

/-- Pairing realized by integration. -/
def Pairs (ν : Measure (MGL n K)) (F : MGL n K → ℂ) (b : ℂ) : Prop :=
  Integrable F ν ∧ b = ∫ g, F g ∂ν

/-- Frobenius reciprocity from c-Ind duality. -/
structure Rich (ν : Measure (MGL n K)) : Prop where
  test (ψ : AddCharacter K) : ∃ f : Test ψ n, eval 1 f = 1
  density (ψ : AddCharacter K) (W : SmRep (MGL n K)) (B : Test ψ n →ₗ[ℂ] W →ₗ[ℂ] ℂ)
    (h : ∀ g f w, B ((Test ψ n).ρ g f) (W.ρ g w) = B f w) :
      ∃ M : wh ψ⁻¹ W, ∀ f w, Pairs ν (fun g => eval g f * whFn M w g) (B f w)

variable {dn : Measure (unip n K)}
variable {dg ν : Measure (MGL n K)}

omit [LocalFld K] [IsUltrametricDist K] in
lemma Pairs.sub {F G : MGL n K → ℂ} {b} (h : Pairs ν F b) (k : Pairs ν G b) :
    Pairs ν (fun g => F g - G g) 0 :=
  ⟨h.1.sub k.1, by rw [integral_sub h.1 k.1, ← h.2, ← k.2, sub_self]⟩

omit [LocalFld K] [IsUltrametricDist K] in
lemma Pairs.unscale {c : ℂ} (hc : c ≠ 0) {F : MGL n K → ℂ} {b}
    (h : Pairs ν (fun g => c * F g) b) :
    Integrable F ν ∧ b = c * ∫ g, F g ∂ν :=
  ⟨by simpa [hc] using h.1.const_mul c⁻¹, h.2.trans (integral_const_mul ..)⟩

variable [BorelSpace K] [dg.IsHaarMeasure]
variable (hq : IsQHaar (unip n K).subtype dn dg ν)
include hq

omit [IsUltrametricDist K] in
private lemma vanishes {F : MGL n K → ℂ} (hc : Continuous F)
    (hi : ∀ (u : unip n K) g, F (u.val*g) = F g)
    (hp : Pairs ν (fun g => (Complex.normSq (F g) : ℂ)) 0) :
    F = 0 := by
  have hr : Integrable (fun g => Complex.normSq (F g)) ν := hp.1.re
  have he := integral_re hp.1
  rw [← hp.2,map_zero] at he
  have h := (integral_eq_zero_iff_of_nonneg (fun _ => Complex.normSq_nonneg _) hr).mp he
  have hm := hc.enorm.measurable
  have hg : (fun g => ‖F g‖ₑ) =ᵐ[dg] 0 := by
    rw [← lintegral_eq_zero_iff hm,hq.lintegral hm]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [h] with g hz
    change ∫⁻ u, ‖F (u.val * g)‖ₑ ∂dn = 0
    simp [hi,Complex.normSq_eq_zero.mp hz]
  refine Measure.eq_of_ae_eq (μ := dg) ?_ hc continuous_const
  exact hg.mono fun _ => enorm_eq_zero.mp

lemma Rich.at_one (rich : Rich ν) {F G : MGL n K → ℂ}
    (hc : IsLocallyConstant F) (hc' : IsLocallyConstant G)
    (hf : ψ⁻¹.IsWhittaker F) (hg : ψ⁻¹.IsWhittaker G)
    (h : ∀ f : Test ψ n, ∃ b, Pairs ν (fun g => eval g f * F g) b ∧
      Pairs ν (fun g => eval g f * G g) b) : F 1 = G 1 := by
  obtain ⟨f,e⟩ := rich.test ψ
  let X (g) := eval g f * F g - eval g f * G g
  have hi (u : unip n K) (g) : X (u.val*g) = X g :=
    congrArg₂ (·-·) ((eval_isWhittaker f).mul_inv hf u g) ((eval_isWhittaker f).mul_inv hg u g)
  have hl : IsLocallyConstant X := ((eval_lc f).mul hc).sub ((eval_lc f).mul hc')
  suffices X = 0 by
    simpa [X,e,sub_eq_zero] using congrFun this 1
  let Z (g) := eval g f * conj (X g)
  have hz : ψ.IsWhittaker Z := by
    intro u g
    unfold Z
    rw [hi, eval_mul f u.property, mul_assoc]
    rfl
  have hs : HasSupport Z := by
    obtain ⟨C,hC,h⟩ := eval_compact f
    exact ⟨C,hC,fun g ne => h g (left_ne_zero_of_mul ne)⟩
  obtain ⟨_,hp,hp'⟩ := h (testOf Z hz ((eval_lc f).mul (hl.comp _)) hs)
  refine vanishes hq hl.continuous hi ?_
  have key : (fun g => (Complex.normSq (X g) : ℂ)) =
      (fun g => Z g * F g - Z g * G g) := by
    funext g
    rw [← Complex.mul_conj]
    unfold Z X
    ring
  rw [key]
  exact hp.sub hp'

end Formula
end OAI.RepresentationTheory.Langlands.Mirabolic
