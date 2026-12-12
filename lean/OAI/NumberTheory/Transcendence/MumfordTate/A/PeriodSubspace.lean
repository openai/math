module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.PeriodLocus
public import OAI.NumberTheory.Transcendence.MumfordTate.A.GeoSub
public import OAI.NumberTheory.Transcendence.Groups.Hodge.System
public import OAI.NumberTheory.Transcendence.Eff.Algebraic

/-! # Stability of rational subspaces -/

public section

open Matrix

namespace OAI.NumberTheory.Transcendence.Effective

open Groups MumfordTate
open scoped KZScope PeriodScope

lemma linSpace_matrix : Can (
    ALL (R : Type) [Field R] [Algebra R ℂ] [ERep R], EIX n,
    ALL s : Submodule ℂ (n → ℂ), linSpace R s ⟶ₑ
      FIND A : Σ d, Matrix n (Fin d) R,
        s = (A.2.map (algebraMap R ℂ)).mulVecLin.range) := by
  eff_intro' R n s +h
  eff_obtain l hl := h
  eff_use (⟨l.length, of (fun i j => l.get j i)⟩)
  · eff
  rw [hl, range_mulVecLin]
  congr 1
  ext v
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hw
    exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨_,List.get_mem l i,rfl⟩

variable [KZPI] [KZAPI]

lemma can_linSpace_of_range : Can (
    EIX n, EIX m, ALL (K : IntermediateField ℚ ℂ), enumerate K ⟶ₑ
      INPUT A : Matrix n m ℂ,
        ALL _ : DefinedOver K (SetLike.coe A.mulVecLin.range), linSpace K A.mulVecLin.range) := by
  eff_intro' n m K A h
  eff_obtain B hB : FIND B : Σ d, Matrix n (Fin d) K,
      (B.2.map (algebraMap K ℂ)).mulVecLin.range = A.mulVecLin.range
  · eff_search
    · obtain ⟨_,hr,_,he⟩ := h.exists_minj_range (Fintype.card_fin _).symm
      obtain ⟨B,rfl⟩ := isRationalPoint_matrix_iff_range.mp hr
      exact ⟨⟨_,B⟩,he⟩
    · eff
    · eff
  rw [← hB]
  eff_apply can_linSpace_range <;> eff

lemma can_dRSub : Can (
    EPER K n X,
      ALL F : IntermediateField ℚ ℂ, enumerate F ⟶ₑ
        ALL s, ALL (_ : DefinedOver F (SetLike.coe (X.dRSub s))),
          linSpace ℚ s ⟶ₑ linSpace F (X.dRSub s)) := by
  eff_intro' K n X _ F s h
  eff_obtain B hB := linSpace_matrix ℚ n s
  · eff
  · eff
  rw [hB, GeoExpr.dRSub_range_mul] at h ⊢
  eff_apply can_linSpace_of_range _ _ _ _ h <;> eff

variable [GQOrbit] [ESATheory] [PIAPI]

theorem can_subspaceAnswers : Can (EPER K n X, subspaceAnswers X) := by
  eff_intro' K n X h s
  eff_obtain A hA := linSpace_matrix ℚ n s
  · eff
  · eff
  have hd : DefinedOver ℚ (SetLike.coe s) := by
    rw [hA]
    exact (isRationalPoint_matrix_iff_range.mpr ⟨A.2,rfl⟩).definedOver_range
  eff_have : esa (· ∈ s)
  · rw [hA]
    simp only [LinearMap.mem_range, mulVecLin_apply]
    esa_eff
  eff_have : getE (X.IsSub s)
  · rw [RSys.isSub_iff_group, and_iff_right hd]
    eff_have := can_esa_group K n X h
    · eff
    · eff
    · eff
    eff_apply esa.decide
    unfold MatStable
    esa_eff
  eff_split
  · eff_intro M hM
    eff_split
    · rw [M.isSub_iff_mt, and_iff_right hd, ← hM.mt_eq]
      eff_have := can_esa_mt K n X h
      · eff
      · eff
      · eff
      eff_apply esa.decide
      unfold MatStable
      esa_eff
    eff_intro hs
    eff_apply can_dRSub K n X h qbar s (((h.subspaces hM s).algebraic hd).mp hs) <;> eff
  obtain ⟨M,hM⟩ := h.mhs
  have iff (ℓ) : (∀ g, MatStable (X.rho ℓ g).val s) ↔ X.IsSub s :=
    ⟨(h.subspaces hM s).stable hd ℓ, fun hs g => hs.stable (.et ℓ g)⟩
  simp only [iff, forall_const]
  eff_split
  · eff_intro ℓ
    eff_split
    · eff
    eff_intro hs
    eff_apply can_dRSub K n X h K s ((iff ℓ).mp hs).defined_dR <;> eff
  eff

end OAI.NumberTheory.Transcendence.Effective
