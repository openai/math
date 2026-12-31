module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Input

/-! Nonnegative HT criterion for the G:split corollary. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Split

open ArithmeticGeometry.Langlands

variable [PeriodRings] {ℓ : ℕ} [Fact ℓ.Prime]

omit [PeriodRings] in
private lemma of_finsum {f : ℤ → Multiset ℤ} {n : ℤ} (h : n ∈ ∑ᶠ m, f m) :
    ∃ m, n ∈ f m := by
  by_cases g : Function.HasFiniteSupport f
  · rw [finsum_eq_sum f g] at h
    obtain ⟨m,_,h⟩ := Multiset.mem_sum.mp h
    exact ⟨m,h⟩
  · rw [finsum_of_not_hasFiniteSupport g] at h
    simp at h

lemma effective {V : FRep (QpBar ℓ) (AbsGal ℚ)}
    (h : ∀ (v : FinPlace ℚ) (e : (resChar v.Comp).val = ℓ) (k : ℤ), 0 < k →
      (V.loc v).DdRFil (pGal v.Comp ℓ e) k = ⊥) :
    V.Effective := by
  intro τ n hn
  by_cases g : ∃ s, pEmbeddingRes s = τ
  · obtain ⟨⟨v,θ⟩,rfl⟩ := g
    change n ∈ V.ht (θ.1.comp (algebraMap _ _)) at hn
    rw [FRep.ht_local, FRep.localHT, FRep.htLabels] at hn
    obtain ⟨i,hit⟩ := of_finsum hn
    obtain ⟨nz,rfl⟩ := Multiset.mem_replicate.mp hit
    by_contra! neg
    apply nz
    rw [FRep.dimDdRFil, h _ _ _ (neg_pos.mpr neg), inf_bot_eq]
    simp
  · rw [FRep.ht, Function.extend_apply' _ _ _ g] at hn
    simp at hn

end OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Split
