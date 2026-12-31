module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.MatchLine

import OAI.NumberTheory.Langlands.FRep.WeightsBasic

/-! # Matched lines and imaginary quadratic twists -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open ArithmeticGeometry.Langlands

open GlobalLanglandsGroup _root_.Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
  {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ}
  {X Y : FRep (QpBar p) (AbsGal F)} {P Q : Param (ZF K e)}

namespace Skew

open _root_.NumberField Classical

def labels (τ : F →+* QpBar p) (m n : ℤ) (σ : F →+* QpBar p) : ℤ :=
  if σ = τ then m else n

lemma either (h : ImagQuad F) {a b : F →+* QpBar p} (hne : a ≠ b)
    (c : F →+* QpBar p) : c = a ∨ c = b := by
  have he : ({a,b} : Finset _) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simp [hne,Embeddings.card,h.1]
  simpa using (he.ge (Finset.mem_univ c))

lemma balanced (h : ImagQuad F) (τ : F →+* QpBar p) (m n : ℤ) :
    LabelBalanced (labels τ m n) (m+n) := by
  intro j a b hab
  have hne : a ≠ b := by
    rintro rfl
    have := h.2
    apply IsTotallyComplex.complexEmbedding_not_isReal (j.comp a)
    unfold ComplexEmbedding.IsReal IsSelfAdjoint; ext x; exact (hab x).symm
  rcases either h hne τ with rfl|rfl
  · simp [labels,Ne.symm hne]
  · simp [labels,hne,add_comm]

end Skew

variable [HasPicard K] [LocPicard K] [PeriodRings] [LocalWDData]
  [LocalAvatar] [AvatarAPI] [InflateRule] [LocSM1 K] [LocalReciprocity]
  [GlobalReciprocity] [GeoAPI] [SatakeAPI K] [ArchAPI K]

lemma labeled (w : ℤ) {k : (F →+* QpBar p) → ℤ} (h : LabelBalanced k (-w)) :
    ∃ X, LineMatch ι X (aut K e ι X) w ∧ ∀ τ, X.ht τ = {k τ} := by
  obtain ⟨X,hg,hd,hk⟩ := AvatarAPI.exists_line h
  exact ⟨X,MatchLine.balanced hg hd (by simpa only [hk,Multiset.sum_singleton] using h),hk⟩

theorem lines_of_picard : Lines K where
  of_line := by
    intro F _ _ e p _ ι X w hd hg hw
    obtain ⟨n,hb,-⟩ := AvatarAPI.balanced hg hd
    have h : LineMatch ι X (aut K e ι X) (-n) := MatchLine.balanced hg hd (by simpa)
    rwa [hw.unique h.hasWeight (by omega)]
  of_balanced := by
    intro F _ _ e p _ ι k w h
    obtain ⟨X,hx,hk⟩ := labeled (K := K) (e := e) (ι := ι) w h
    exact ⟨X,_,hx,hk⟩
  imag := by
    intro F _ _ e p _ ι h w
    obtain ⟨τ⟩ := (inferInstance : Nonempty (F →+* QpBar p))
    have hb := Skew.balanced h τ (-w) 0
    rw [add_zero] at hb
    obtain ⟨X,hx,-⟩ := labeled (K := K) (e := e) (ι := ι) w hb
    exact ⟨X,_,hx⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity
