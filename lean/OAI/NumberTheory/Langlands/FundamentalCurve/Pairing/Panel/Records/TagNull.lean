module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Panel.TagTensor
import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Decompose

/-! # Null arrays from tags -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Panel

open Analysis.Langlands

open CategoryTheory Forms Filter Topology HeckeLFunctions

variable {k : Type} [Field k] [Points k]
  {n : ℕ} {K : Kit k} {b : Bunch K.G.Z n}
  {B : CommAlgCat.{0} k} {d : Deco B} {F : Panel K b B} {m : Marking K b}
  {W : Type*} [AddCommGroup W] [Module ℝ W] {f : Symbol d →+ W}

/-- If an array records zero, then eventually after folding it can be
written in null form. -/
theorem Records.null {y} (hy : F.Records m f 0 y) (h : F.Rates m d) :
    ∃ (N : ℕ → ℕ) (c s : ∀ j, Fin (N j) → ℝ) (x : ∀ j, Fin (N j) → Symbol d),
    (∀ j, y j = ∑ i, c j i • Square.sq ℝ (f (x j i))) ∧
    (∀ j i, 0 < s j i) ∧
    Tendsto (fun j => ∑ i, |c j i| * s j i ^ 2) atTop (𝓝 0) ∧
    ∀ᶠ r in F.folds d, ∃ b : Budget B, b.Valid d ∧ ∀ j i, ∀ᶠ l in atTop,
      b.Pays (𝟙 _) d ((Symbol.map r.hom (x j i)) l) (s j i) := by
  obtain ⟨x,hx,ht⟩ := hy
  obtain ⟨e,_,ep,et⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let price j := ‖F.tensorTag m d (x j)‖ + e j
  have ht' : Tendsto price atTop (𝓝 0) := by simpa using ht.norm.add et
  choose N c z s he hs hp using fun j => decompose_tol _ _
    (show ‖F.tensorTag m d (x j)‖ < price j from lt_add_of_pos_right _ (ep _))
  refine ⟨N,fun j i => c j i,s,fun j i => F.ink m d (z j i),?_,?_,?_,?_⟩
  · intro j
    rw [← hx, ← he, map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_smul, Square.sq_def, prints_mul]
    rfl
  · exact fun j i => (norm_nonneg _).trans_lt (hs j i)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht'
      (fun _ => ?_) (fun j => (hp j).le)
    exact Finset.sum_nonneg fun _ _ => by positivity
  · let u (i : Σ j, Fin (N j)) := z i.1 i.2
    filter_upwards [h (fun i => F.ink m d (u i)) (fun i => F.tag m d (u i))
      (fun i => s i.1 i.2) (fun i => (u i).property) (fun i => hs ..)]
      with r ⟨a,ha,hr⟩
    exact ⟨a,ha,fun j i => hr ⟨j,i⟩⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Panel
