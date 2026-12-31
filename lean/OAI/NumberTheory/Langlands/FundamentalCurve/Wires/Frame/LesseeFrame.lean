module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Debit.DebitBound
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.FrameBasic

/-! # Debit indexed on wires implies debit in a frame -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame

open Shadow
open scoped Ac

variable {G : Ground} {A : Arena G} {k : Type} [Field k]
variable {W : Wires A k} [W.Laws] {P : Pool W.Live} {d : Model k P}
variable {F : W.Frame d} {s : Scores A d.R}
variable {δ : {X : W.C} → A.Pt → Mor X X → ℝ}

private theorem extbill (h : F.Good s) (D : W.Debit δ)
    (u v : P.Word) (hu : u.rows ⊆ v.rows) (f g)
    (hf : W.score.rat f) (e : F.put u f = F.put v g) (p) :
    δ p g * (W.size v.obj)⁻¹ = δ p f * (W.size u.obj)⁻¹ := by
  obtain ⟨Y,i,hy,hi,k⟩ := h.extend u v hu
  rw [← h.inj v ((k f).symm.trans e),
      D.iso p i hi ((W.whisker Y hy).rat hf), D.wr p hf,
      ← W.size_iso i, W.size_tensor, mul_assoc, mul_inv_rev, ← mul_assoc (W.size Y),
      mul_inv_cancel₀ hy.ne', one_mul]



omit [W.Laws] in
private theorem common (h : F.Sound) {ι : Type} [Fintype ι] (x : ι → d.R) :
    ∃ w, ∀ i, ∃ f, F.put w f = x i := by
  classical
  choose S k using fun i => d.cover (x i)
  obtain ⟨w,hw⟩ := P.exists_word (Finset.univ.biUnion S)
  exact ⟨w,fun i => h.exists_put w (d.mono
    (hw.symm ▸ Finset.subset_biUnion_of_mem S (Finset.mem_univ i)) (k i))⟩


private theorem port (h : F.Good s) (D : W.Debit δ) :
    ∃ Δ : A.Pt → d.R → ℝ,
      ∀ (u : P.Word) (p) (f : Mor u.obj u.obj), W.score.rat f →
        Δ p (F.put u f) = δ p f * (W.size u.obj)⁻¹ := by
  classical
  choose v g put using h.cover
  refine ⟨fun p x => δ p (g x) * (W.size (v x).obj)⁻¹,fun u p f hf => ?_⟩
  let x := F.put u f
  have k := put x
  have r := (h.pres u).rat hf
  have z := (h.pres (v x)).rat_iff.mp (show s.rat _ from k.symm ▸ (show s.rat x from r))
  obtain ⟨w,hw⟩ := P.exists_word (u.rows ∪ (v x).rows)
  have l : u.rows ⊆ w.rows := hw.symm ▸ Finset.subset_union_left
  obtain ⟨m,e⟩ := h.exists_put w (d.mono l (h.mem u f))
  exact (extbill h D (v x) w (hw.symm ▸ Finset.subset_union_right)
    _ _ z (k.trans e.symm) p).symm.trans (extbill h D u w l _ _ hf e.symm p)


theorem Good.hasDebit (h : F.Good s) (H : W.HasDebit) : Scores.HasDebit d s := by
  obtain ⟨δ,D⟩ := H
  obtain ⟨Δ,k⟩ := port h D
  refine ⟨Δ,?_⟩
  constructor
  · intro p x hx
    obtain ⟨w,f,rfl⟩ := h.cover x
    have r := (h.pres w).rat_iff.mp hx
    rw [k w p f r]
    exact mul_nonneg (D.nonneg _ r) (h.pres w).pos.le
  · intro x hx
    obtain ⟨w,f,rfl⟩ := h.cover x
    have r := (h.pres w).rat_iff.mp hx
    simp only [k w _ f r]
    exact (D.continuous r).mul continuous_const
  · intro p x hx
    obtain ⟨w,f,rfl⟩ := h.cover x
    have r := (h.pres w).rat_iff.mp hx
    rw [k w p f r, (h.pres w).strictAt_iff, D.strict r,
        mul_eq_zero, or_iff_left (h.pres w).pos.ne']
  · intro σ p x hx
    obtain ⟨w,f,rfl⟩ := h.cover x
    have r := (h.pres w).rat_iff.mp hx
    rw [h.move, k w p f r]
    exact k (w.move σ) p f r
  · intro ι _ _ m p x a b hx he
    obtain ⟨w,c⟩ := common h.toSound
      (Sum.elim x (Sum.elim (Function.uncurry a) (Function.uncurry b)))
    choose f hf using fun i => c (.inl i)
    choose g hg using fun i j => c (.inr (.inl (i,j)))
    choose n hn using fun i j => c (.inr (.inr (i,j)))
    change ∀ i, _ = x i at hf
    change ∀ i j, _ = a i j at hg
    change ∀ i j, _ = b i j at hn
    have r i : W.score.rat (f i) := (h.pres w).rat_iff.mp (by rw [hf]; exact hx _)
    simp only [← hf, k _ _ _ (r _), ← Finset.sum_mul]
    rw [← div_eq_mul_inv, div_le_iff₀ (word_pos w)]
    refine D.bound p f g n r (fun i j => (h.pres w).strictAt_iff.mp ?_)
    have sum : F.put w (∑ l, n l j ≫ₐ g i l) =
        ∑ l, F.put w (n l j ≫ₐ g i l) := map_sum (h.putHom w) _ _
    simpa only [h.sub, apply_ite (F.put w), hf, h.zero, sum, h.seq, hg, hn] using he i j

end OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame
