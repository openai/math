module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Exact.Local
public import OAI.NumberTheory.Langlands.ModelsAPI
public import OAI.NumberTheory.Langlands.GeoSign
public import Mathlib.RingTheory.Valuation.Integral
import Mathlib.FieldTheory.Galois.Infinite

/-!
# Effective twists
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Exact

open FRep Polynomial _root_.Filter WeilDegree
local notation "Q" => AlgClosure ℚ

variable {F : Type} [Field F] [NumberField F]

open _root_.NumberField

structure EffectiveRoots (E : IntermediateField ℚ Q) (B : Multiset Q) (d q : ℕ) (n : ℤ) :
    Prop where
  cardinal : B.card = d
  coeff (i : ℕ) : ((B.map (X - C ·)).prod).coeff i ∈ E
  valuation (x) : x ∈ B →
    ∀ {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation Q Γ),
      v (q : Q) ^ (2*n+1) ≤ v x ∧ v x ≤ 1
  trace (m : ℕ) :
    ∃ b : E, b.val = (B.map (· ^ m)).sum ∧ IsIntegral ℤ b ∧
      ∀ σ : E →+* ℂ, ‖σ b‖ ≤ d * (q : ℝ) ^ (m * (2*n+1) / 2 : ℝ)

structure EffectiveTwist [PeriodRings] [LocalWDData] : Prop where
  result {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (X : FRep (QpBar p) (AbsGal F)) :
    X.Geometric → X.Simple → X.arithWeight = 1 →
    (∀ v : InfinitePlace F, v.IsReal → X.dim = 2 * X.plusDim v) ∧
    ∀ᶠ n : ℤ in atTop,
      let S := X.tate n
      S.Geometric ∧ S.HTRange 0 (2*n+1) ∧
      ∀ (j : Q →+* QpBar p) (E : IntermediateField ℚ Q), X.PolynomialsOver j E →
      ∀ v : FinPlace F, (X.wd v).Unramified →
        (S.wd v).Unramified ∧ ∃ B, B.map j = (poly S v).roots ∧ EffectiveRoots E B X.dim v.q n


variable {E : IntermediateField ℚ Q} {B : Multiset Q} {d q : ℕ} {n : ℤ}

private theorem bound {r : ℝ} (h : ∀ x ∈ B, IsIntegral ℤ x ∧ HasAllNorm x r) (m : ℕ) :
    IsIntegral ℤ (B.map (· ^ m)).sum ∧
      AllNormLe (B.map (· ^ m)).sum (B.card * r ^ m) := by
  induction B using Multiset.induction with
  | empty =>
    simp only [Multiset.map_zero, Multiset.sum_zero, Multiset.card_zero, Nat.cast_zero, zero_mul]
    exact ⟨isIntegral_zero, hasAllNorm_zero.le⟩
  | cons x B ih =>
    obtain ⟨a,b⟩ := h x (by simp)
    obtain ⟨c,d⟩ := ih (fun y hy => h y (by simp [hy]))
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one,
      add_comm (B.card : ℝ), add_mul, one_mul]
    exact ⟨(a.pow m).add c,(b.pow m).le.add d⟩

theorem effectiveRoots (hd : B.card = d) (gal : ∀ σ : Gal(Q/ℚ), σ ∈ E.fixingSubgroup →
      B.map (σ : Q → Q) = B)
    (h : ∀ x ∈ B, x ≠ 0 ∧ IsIntegral ℤ x ∧ IsIntegral ℤ ((q : Q) ^ (2*n+1) / x) ∧
      HasAllNorm x ((q : ℝ) ^ ((2*n+1) / 2 : ℝ))) :
    EffectiveRoots E B d q n where
  cardinal := hd
  coeff i := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup E]
    rintro ⟨σ,hσ⟩
    change σ.toRingEquiv.toRingHom _ = _
    rw [← coeff_map, Polynomial.map_multiset_prod]
    conv_rhs => rw [← gal σ hσ]
    simp [Multiset.map_map]
  valuation x hx Γ _ v := by
    obtain ⟨a,b,c,-⟩ := h x hx
    have hv {y} (i : IsIntegral ℤ y) : v y ≤ 1 :=
      (Valuation.integer.integers v).isIntegral_iff_v_le_one.mp i.tower_top
    have l := hv c
    rw [map_div₀, map_zpow₀] at l
    exact ⟨(div_le_one₀ (pos_iff_ne_zero.mpr ((map_ne_zero v).mpr a))).mp l, hv b⟩
  trace m := by
    obtain ⟨i,l⟩ := bound (fun x hx => ⟨(h x hx).2.1,(h x hx).2.2.2⟩) m
    have e : (B.map (· ^ m)).sum ∈ E := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup E]
      rintro ⟨σ,hσ⟩
      change σ _ = _
      rw [map_multiset_sum]
      conv_rhs => rw [← gal σ hσ]
      simp [Multiset.map_map]
    rw [hd, ← Real.rpow_mul_natCast (by positivity), div_mul_eq_mul_div, mul_comm _ (m:ℝ)] at l
    exact ⟨⟨_,e⟩,rfl, (isIntegral_algebraMap_iff (B := Q)).mp i,
      fun σ => AllNormLe.norm_le ((allNormLe_map_iff σ).mpr ((allNormLe_map_iff (algebraMap E Q)).mp l))⟩

theorem twist_roots_model {L : Type} [Field L] (P : L[X]) (j : Q →+* L)
    (h : ∀ i, ∃ x ∈ E, j x = P.coeff i) (q : ℕ) (n : ℤ) :
    ∃ B : Multiset Q, B.map j = P.roots.map (fun x => (q:L) ^ n * x) ∧
      ∀ σ : Gal(Q/ℚ), σ ∈ E.fixingSubgroup → B.map (σ : Q → Q) = B := by
  obtain ⟨p,rfl⟩ : P ∈ lifts (j.comp (algebraMap E Q)) := by
    rw [lifts_iff_coeff_lifts]
    intro i
    obtain ⟨x,hx,e⟩ := h i
    exact ⟨⟨x,hx⟩,e⟩
  let p' := p.map (algebraMap E Q)
  refine ⟨p'.roots.map (fun x => (q:Q)^n * x), ?_, ?_⟩
  · change _ = (p.map _).roots.map _
    rw [← Polynomial.map_map, (IsAlgClosed.splits p').roots_map]
    simp [Multiset.map_map]
  · intro σ hσ
    have e : p'.roots.map (σ : Q → Q) = p'.roots := by
      have : σ.toRingEquiv.toRingHom.comp (algebraMap E Q) = algebraMap E Q :=
        RingHom.ext (fun x => (E.mem_fixingSubgroup_iff σ).mp hσ x x.property)
      change p'.roots.map σ.toRingEquiv.toRingHom = _
      rw [← (IsAlgClosed.splits p').roots_map]
      simp only [p', Polynomial.map_map, this]
    conv_rhs => rw [← e]
    simp [Multiset.map_map]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Exact
