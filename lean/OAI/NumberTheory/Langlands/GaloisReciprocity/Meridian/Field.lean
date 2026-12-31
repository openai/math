module

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import OAI.NumberTheory.Langlands.ImagSplit
public import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.FieldTheory.KummerPolynomial

/-!
# Gaussian field basics
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Meridian

open NumberField Polynomial
open scoped ComplexConjugate

local instance prime5 : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

open IntermediateField

private lemma i5 : ∃ z : ℚ_[5], z ^ 2 = -1 := by
  have h2 := (PadicInt.norm_natCast_eq_one_iff (p := 5) (n := 2)).mpr (by decide)
  have h5 := PadicInt.norm_p (p := 5)
  obtain ⟨z,h,-⟩ := hensels_lemma (p := 5) (F := (X ^ 2 + 1 : ℤ[X])) (a := 2) (by
    norm_num [derivative_X_pow] at h2 h5 ⊢
    rw [map_ofNat,h2,h5]; norm_num)
  simp [← eq_neg_iff_add_eq_zero] at h
  exact ⟨z, by simpa using congrArg (algebraMap ℤ_[5] ℚ_[5]) h⟩

/-- A Gaussian field with a chosen 5-adic embedding. -/
structure District (F : Type) [Field F] [NumberField F] where
  quad : ImagQuad F
  has_i : ∃ x : F, x ^ 2 = -1
  loc : F →+* ℚ_[5]

theorem district_exists :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F), Nonempty (District F) := by
  obtain ⟨x,hx⟩ := i5
  let p : ℚ[X] := X ^ 2 - C (-1)
  have h : aeval x p = 0 := by simp [p,hx]
  have m : p.Monic := monic_X_pow_sub_C _ (by decide)
  have hi : IsIntegral ℚ x := ⟨_,m,h⟩
  let F := ℚ⟮x⟯
  have : FiniteDimensional ℚ F := adjoin.finiteDimensional hi
  let : NumberField F := .of_module_finite ℚ F
  let y : F := ⟨x, mem_adjoin_simple_self ℚ x⟩
  have hy : y ^ 2 = -1 := Subtype.ext hx
  refine ⟨F, _, _, ⟨⟨⟨?_,?_⟩, ⟨y,hy⟩, F.val.toRingHom⟩⟩⟩
  · have hirr : Irreducible p :=
      X_pow_sub_C_irreducible_of_prime Nat.prime_two (by intro z; nlinarith [sq_nonneg z])
    have he := minpoly.eq_of_irreducible hirr h
    rw [m.leadingCoeff,inv_one,map_one,mul_one] at he
    rw [adjoin.finrank hi, ← he, natDegree_X_pow_sub_C]
  · refine ⟨fun v => InfinitePlace.not_isReal_iff_isComplex.mp fun hv => ?_⟩
    have w := congrArg (InfinitePlace.embedding_of_isReal hv) hy
    rw [map_pow,map_neg,map_one] at w
    exact (sq_nonneg _).not_gt (w.trans_lt (by norm_num))

namespace District

variable {F : Type} [Field F] [NumberField F] (D : District F)

open Classical

include D

lemma two (τ : F →+* ℂ) :
    Finset.univ = ({τ, ComplexEmbedding.conjugate τ} : Finset _) := by
  have := D.quad.2
  have h := ComplexEmbedding.isReal_iff.not.mp
    (IsTotallyComplex.complexEmbedding_not_isReal τ)
  symm
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  rw [Finset.card_univ, Embeddings.card, D.quad.1, Finset.card_pair (Ne.symm h)]

lemma small (τ : F →+* ℂ) (x : F) (hx : IsIntegral ℤ x) (h : ‖τ x‖ < 1) :
    x = 0 := by
  by_contra ne
  obtain ⟨n,hn,e⟩ := Embeddings.pow_eq_one_of_norm_le_one F ℂ ne hx fun σ => by
    have hs := Finset.mem_univ σ
    rw [D.two τ,Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact h.le
    change ‖conj (τ x)‖ ≤ _
    simpa using h.le
  exact (pow_lt_one₀ (norm_nonneg _) h hn.ne').ne (by rw [← norm_pow,← map_pow,e,map_one,norm_one])

set_option backward.isDefEq.respectTransparency.types false in
lemma integral_iff (τ : F →+* ℂ) :
    ∃ f : GaussianInt ≃+* 𝓞 F, ∀ a, τ (f a) = (a : ℂ) := by
  obtain ⟨i,hi⟩ : ∃ i : F, τ i = Complex.I := by
    obtain ⟨x,hx⟩ := D.has_i
    have : (τ x) ^ 2 = Complex.I ^ 2 := by rw [← map_pow,hx,map_neg,map_one,Complex.I_sq]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp this with e|e
    · exact ⟨_,e⟩
    · exact ⟨-x, by rw [map_neg,e,neg_neg]⟩
  have sq : i ^ 2 = -1 := τ.injective (by simp [hi])
  let u : 𝓞 F := ⟨i, show IsIntegral ℤ i from
    ⟨_, monic_X_pow_add_C 1 (n := 2) (by decide), by simp [sq]⟩⟩
  let f : GaussianInt →+* 𝓞 F := Zsqrtd.lift ⟨u, by
    simp
    exact Subtype.ext (show i * i = _ by rwa [← pow_two])⟩
  have e (a) : τ (f a) = (a : ℂ) := by
    rw [GaussianInt.toComplex_def]
    change τ ((algebraMap (𝓞 F) F) (a.re + a.im * u)) = _
    simp [u,hi]
  refine ⟨.ofBijective f ⟨?_,?_⟩,e⟩
  · intro a b h
    exact GaussianInt.toComplex_inj.mp (by rw [← e,← e,h])
  intro x
  let a : GaussianInt := ⟨round (τ x).re, round (τ x).im⟩
  refine ⟨a, Subtype.ext (sub_eq_zero.mp (D.small τ ((x : F) - f a)
    (x.property.sub (f a).property) ?_)).symm⟩
  rw [map_sub, e, ← abs_of_nonneg (norm_nonneg _), ← sq_lt_one_iff_abs_lt_one]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, GaussianInt.toComplex_def₂]
  have h (t : ℝ) := pow_le_pow_left₀ (abs_nonneg _) (abs_sub_round t) 2
  simp only [sq_abs] at h
  dsimp only [a]
  nlinarith [h (τ x).re, h (τ x).im]

/-- Identify Gaussian integers via the chosen archimedean orientation. -/
def gaussian (τ : F →+* ℂ) : GaussianInt ≃+* 𝓞 F :=
  (D.integral_iff τ).choose

lemma embed_gaussian (τ : F →+* ℂ) (x : GaussianInt) :
    τ (D.gaussian τ x) = x :=
  (D.integral_iff τ).choose_spec x

lemma pid : IsPrincipalIdealRing (𝓞 F) :=
  IsPrincipalIdealRing.of_surjective _ (D.gaussian (Classical.ofNonempty)).surjective

lemma square_unit (x : 𝓞 F) (hx : IsUnit x) : x ^ 2 = 1 ∨ x ^ 2 = -1 := by
  let e := D.gaussian (Classical.ofNonempty)
  rw [← e.symm.injective.eq_iff, ← e.symm.injective.eq_iff (b := -1)]
  simp only [map_pow,map_neg,map_one]
  have h := (Zsqrtd.norm_eq_one_iff' (by decide) _).mpr (hx.map e.symm)
  generalize e.symm x = a at h ⊢
  obtain ⟨a,b⟩ := a
  change a * a - -1 * b * b = 1 at h
  have al : -1 ≤ a := by nlinarith [sq_nonneg a, sq_nonneg b]
  have ah : a ≤ 1 := by nlinarith [sq_nonneg a, sq_nonneg b]
  have bl : -1 ≤ b := by nlinarith [sq_nonneg a, sq_nonneg b]
  have bh : b ≤ 1 := by nlinarith [sq_nonneg a, sq_nonneg b]
  interval_cases a <;> interval_cases b <;> first | decide | exfalso; norm_num at h

lemma injective_unit (f : 𝓞 F →+* ZMod 5) :
    Function.Injective (Units.map f.toMonoidHom) := by
  apply (injective_iff_map_eq_one _).mpr
  intro x h
  have e : f x = 1 := congrArg Units.val h
  apply Units.ext
  rcases D.square_unit x x.isUnit with h|h
  · rcases sq_eq_one_iff.mp h with t|t
    · exact t
    · rw [t,map_neg,map_one] at e
      exact absurd e (by decide)
  · exact absurd (show (-1 : ZMod 5) = 1 by
      calc _ = f (-1) := by simp
           _ = _ := by rw [← h,map_pow,e,one_pow]) (by decide)

lemma surjective_unit (f : 𝓞 F →+* ZMod 5) :
    Function.Surjective (Units.map f.toMonoidHom) := by
  obtain ⟨i,hi⟩ := D.has_i
  let u : 𝓞 F := ⟨i, show IsIntegral ℤ i from
    ⟨_, monic_X_pow_add_C 1 (n := 2) (by decide), by simp [hi]⟩⟩
  have hu : u ^ 2 = -1 := Subtype.ext hi
  have eu : IsUnit u := (isUnit_pow_iff (show 2 ≠ 0 by decide)).mp (by rw [hu]; simp)
  intro x
  have : ∀ i x : ZMod 5, i ^ 2 = -1 → x ≠ 0 → x = 1 ∨ x = -1 ∨ x = i ∨ x = -i := by decide
  rcases this (f u) x (by rw [← map_pow,hu,map_neg,map_one]) x.ne_zero with h|h|h|h
  · exact ⟨1, Units.ext ((map_one f).trans h.symm)⟩
  · exact ⟨-1, Units.ext ((show f (-1) = _ by simp).trans h.symm)⟩
  · exact ⟨eu.unit, Units.ext h.symm⟩
  · exact ⟨-eu.unit, Units.ext ((map_neg f u).trans h.symm)⟩

end District
end OAI.NumberTheory.Langlands.GaloisReciprocity.Meridian
