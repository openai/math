module

public import OAI.NumberTheory.Langlands.WeightMonodromy.NormalLaw.Data
import OAI.NumberTheory.Langlands.LFunctionContinuation

/-!
# Partial Euler product
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.NormalLaw

open PNT EulerData Filter

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {X : FRep (QpBar p) (AbsGal F)}
  {ι : QpBar p ≃+* ℂ} {w : ℤ} {D : EulerData F}

private theorem absolutely {a : ℝ} (h : D.HasGrowth a) {s : ℂ} (hs : a + 1 < s.re) :
    Summable (fun v => ‖D.localFinite v s - 1‖) := by
  choose L hL he using h.localFinite_hasSum_logTerm (s := s) (by linarith)
  have hsum : Summable L :=
    ((h.hasSum_logTerm hs).prod_fiberwise hL).summable
  refine Summable.of_norm_bounded_eventually
    (hsum.norm.mul_left 2) ?_
  filter_upwards [hsum.tendsto_cofinite_zero.norm.eventually
    (ge_mem_nhds (by norm_num : ‖(0 : ℂ)‖ < 1))] with v hv
  rw [Real.norm_of_nonneg (norm_nonneg _), ← he]
  exact Complex.norm_exp_sub_one_le hv

theorem Presents.growth (h : Presents D X ι w) : D.HasGrowth ((w : ℝ) / 2) := by
  simpa [translate_translate] using h.admissible.tempered.growth.translate (-((w : ℂ) / 2))

theorem Presents.continuation (h : Presents D X ι w) : D.HasContinuation := by
  simpa [translate_translate] using h.admissible.continuation.translate (-((w : ℂ) / 2))

theorem Presents.order (h : Presents D X ι w)
    (s : ℂ) (hs : ((w : ℝ) + 1) / 2 < s.re) :
    D.L.ord s = if s = (w : ℂ) / 2 + 1 then -(X.tateMult w : ℤ) else 0 := by
  let t := s - (w : ℂ) / 2
  have ht : 1 / 2 < t.re := by simp [t]; linarith
  rw [← sub_add_cancel s ((w : ℂ) / 2), ← MerUnits.ord_translate, sub_add_cancel,
    ← h.continuation.L_translate, ← h.admissible.tempered.ord_completed
      (show 0 < t.re by linarith)]
  split
  · rename_i eq
    dsimp only [t]
    rw [eq, add_sub_cancel_left, h.admissible.at_one]
  · rename_i ne
    apply le_antisymm
    · exact le_of_not_gt (fun h' => ht.ne' (h.onLine _ h'))
    · by_contra! neg
      rcases h.admissible.poles t neg with eq|eq
      · rw [eq] at ht
        norm_num at ht
      · exact ne (by rw [← eq]; dsimp only [t]; ring)

theorem Presents.partialContinuation (h : Presents D X ι w)
    (S : Finset (FinPlace F)) (hg : ∀ v ∉ S, X.Good v) :
    ∃ L, PartialContinuation X ι w S L := by
  have eq (s : ℂ) :
      partialFactor X ι S s = fun v => (D.omit S).localFinite v s := by
    funext v
    rw [localFinite_apply, roots_omit]
    by_cases hv : v ∈ S
    · simp [hv, partialFactor]
    · simp [hv, h.roots (hg v hv), partialFactor, Multiset.map_map]
  refine ⟨(D.omit S).L, ?_, ?_, ?_, ?_⟩
  · intro s hs
    rw [eq]
    exact absolutely (h.growth.omit S) hs
  · intro s hs
    rw [eq]
    exact (h.continuation.omit S).hasProd (h.growth.omit S) hs
  · intro s hs he
    rw [h.continuation.ord_L_omit S h.growth (by linarith), h.order s hs, ite_eq_right he]
  · rw [h.continuation.ord_L_omit S h.growth (by simp), h.order _ (by simp; linarith), ite_eq_left rfl]

end OAI.NumberTheory.Langlands.WeightMonodromy.NormalLaw
