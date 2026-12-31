module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.SplitLoss
public import OAI.NumberTheory.Langlands.ED.Upper.UpperPath
import OAI.NumberTheory.Langlands.ED.Width.WidthBlockBasic

/-! # A step-affine excess depends on one corner -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.WindUp

open ArithmeticIntersections Arith ED
open scoped Ac InnerProductSpace


open Renewal Width Filter Topology

variable {d e : Type} [Fintype d] [Fintype e]

abbrev pd (d : Type) : Set (Width d) := {W | W.Positive}

lemma pd_upper (d : Type) [Fintype d] : Upper (pd d) := by
  simpa [pd] using Upper.above (0 : Width d)

omit [Fintype d] in
lemma pd_mem {D : Set (Width d)} (hd : Upper D) (zero : 0 ∈ D)
    {W} (h : W ∈ pd d) : W ∈ D :=
  hd.up zero (by simpa using Positive.nonneg h)

lemma larger_diagonal (W : Width d) :
    ∃ x : d → ℚ, (∀ i, 0 < x i) ∧ Nonneg (diag x - W) := by
  classical
  obtain ⟨q,hq,h⟩ := ((eventually_gt_atTop (0 : ℚ)).and
    (positive_one.eventually_smul_sub W)).exists
  exact ⟨q • 1, fun i => by simpa, by rw [diag_smul,diag_one]; exact h.nonneg⟩

omit [Fintype d] in
lemma diag_mem {D : Set (Width d)} (hd : IsDomain D) (zero : 0 ∈ D)
    {x} (hx : ∀ i, 0 < x i) : diag x ∈ D := by
  simpa using hd.add_diag zero x (fun i => (hx i).le)

lemma larger_pair {W : Width (d ⊕ e)} {X : Width d}
    (hp : Positive (X - W.corner Sum.inl)) :
    ∃ y : e → ℚ, (∀ i, 0 < y i) ∧ Nonneg (X.sum (diag y) - W) := by
  obtain ⟨V,_,h⟩ := Upper.univ.larger_left hp
  obtain ⟨y,hy,k⟩ := larger_diagonal V
  refine ⟨y,hy,?_⟩
  rw [← sub_add_sub_cancel _ (X.sum V) W, ← sum_sub, sub_self]
  exact (nonneg_zero.sum k).add h

omit [Fintype d] in
lemma step_scale {D : Set (Width d)} {f : Width d → ℝ}
    (hf : StepAffine D f) (a : ℝ) : StepAffine D (fun W => a * f W) := by
  intro W hw x
  rw [mul_left_comm, hf hw, mul_add]

/-- If a step-affine nonnegative function on the open positive cone
depends on the first corner alone on splits (even just with positive
diagonal second block), then the same formula holds everywhere,
provided the comparison function is continuous and step-affine. -/
theorem one_corner {f : Width (d ⊕ e) → ℝ} {g : Width d → ℝ}
    (hf : StepAffine (pd _) f) (hn : ∀ W ∈ pd _, 0 ≤ f W)
    (hs : ∀ (X : Width d), X.Positive → ∀ y, (∀ i, 0 < y i) → f (X.sum (diag y)) = g X)
    (hg : StepAffine (pd d) g)
    (hc : ∀ (X : Width d), X.Positive → ∀ (U : Width d), U.Positive →
      Tendsto (fun q : ℚ => g (X + q • U)) (𝓝[>] 0) (𝓝 (g X))) :
    ∀ W ∈ pd _, f W = g (W.corner Sum.inl) := by
  classical
  have co : ∀ W ∈ pd (d ⊕ e), (W.corner Sum.inl).Positive :=
    fun _ hw => Positive.corner hw Sum.inl_injective
  have le : ∀ W ∈ pd _, f W ≤ g (W.corner Sum.inl) := by
    intro W hw
    apply ge_of_tendsto (hc _ (co _ hw) _ positive_one)
    filter_upwards [self_mem_nhdsWithin] with q hq
    obtain ⟨y,hy,h⟩ := larger_pair (W := W) (X := W.corner Sum.inl + q • 1)
      (by simpa using positive_one.smul (show 0 < q from hq))
    rw [← hs _ ((co _ hw).add (positive_one.smul hq)) _ hy]
    exact hf.mono (pd_upper _) hn hw h
  have st : StepAffine (pd (d ⊕ e)) (fun W => g (W.corner Sum.inl)) := by
    intro W hw x
    exact hg (co W hw) (x ∘ Sum.inl)
  intro W hw
  obtain ⟨y,hy,h⟩ := larger_pair (W := W) (X := W.corner Sum.inl + 1)
    (by simpa using positive_one (d := d))
  have b := (st.sub hf).mono (pd_upper _) (fun U hu => sub_nonneg.mpr (le _ hu)) hw h
  rw [hs _ ((co _ hw).add positive_one) _ hy, corner_inl, sub_self] at b
  exact le_antisymm (le _ hw) (sub_nonpos.mp b)

end OAI.NumberTheory.Langlands.FundamentalCurve.WindUp
