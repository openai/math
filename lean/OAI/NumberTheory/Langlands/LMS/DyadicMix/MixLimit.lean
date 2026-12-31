module

public import OAI.NumberTheory.Langlands.LMS.DyadicMix
public import OAI.NumberTheory.Langlands.BT.Limit.Rep.LimitGaussZero

/-!
# Dyadic mixes through BT limits
-/

@[expose] public section
noncomputable section

open Filter Topology
namespace OAI.NumberTheory.Langlands.LMS.DyadicMix

variable {I : Type*} {u : Ultrafilter I} {C : I → Ac} [∀ i, Tensor (C i)] [∀ i, Rows (C i)]
    {D : Ac} [Tensor D] [Rows D] {S : ∀ i, LMS (C i)} {a : ∀ i, Row (C i)} {T : LMS D} {A : Row D}
    {X : Type*} [Dist X] {Xi : I → Type*} [∀ i, Dist (Xi i)]

/-- Mix at the limit, using representatives of inputs, whenever the input
metrics on these points converge (taking account of any rescaling), the
diagonal values are lifted and the inputs admit mixes. -/
lemma ultra (L : BT.Limit u (fun i => S i (a i)) (T A)) (r : ∀ i, X → Xi i)
    (s : I → ℝ) {t : ℝ}
    (hd : ∀ x y, Tendsto (fun i => s i * dist (r i x) (r i y) ^ 2) u (𝓝 (t * dist x y ^ 2)))
    {k} {f : X → T A} (g : ∀ i, Xi i → S i (a i))
    (hf : ∀ x, L.Rep (fun i => g i (r i x)) (f x))
    (h : ∀ᶠ i in u, DyadicMix (s i) (g i) k) : DyadicMix t f k := by
  let F := Fin (2^k)

  choose! m cut dm gm using fun i (hi : DyadicMix (s i) (g i) k) => hi
  let v (x : F → X) (i : I) := m i (fun j => r i (x j))
  have diag (x) : L.Rep (v (fun _ => x)) (f x) :=
    (hf x).congr <| h.mono fun i hi => (cut i hi _).symm
  have dlim (x y : F → X) : Tendsto (fun i => dist (v x i) (v y i) ^ 2) u
      (𝓝 (t * ((∑ j, dist (x j) (y j) ^ 2) / 2^k))) := by
    rw [← mul_div_assoc, Finset.mul_sum]
    refine ((tendsto_finsetSum Finset.univ (fun j _ => hd (x j) (y j))).div_const _).congr' ?_
    filter_upwards [h] with i hi
    dsimp only [v]
    rw [dm i hi, ← mul_div_assoc, Finset.mul_sum]
  have bd (x) : BT.Bounded u (v x) := by
    let c := x (⟨0, by positivity⟩ : F)
    have hz := (dlim (fun _ => c) x).sqrt
    simp only [Real.sqrt_sq dist_nonneg] at hz
    exact (diag c).bounded.of_tendsto_dist hz
  choose w hw using fun x => (L.rep_iff _).mpr (bd x)
  have p (x) : IsGauss₀ (w x) ∧ L.Strong (v x) (w x) :=
    (hw x).gauss_zero <| h.mono fun i hi => gm i hi _
  exact ⟨w, fun x => (hw _).unique (diag x),
    fun x y => tendsto_nhds_unique (((p x).2.tendsto_dist (p y).2).pow 2) (dlim x y),
    fun x => (p x).1⟩

lemma ultra_fixed (L : BT.Limit u (fun i => S i (a i)) (T A)) {t : ℝ}
    {k} {f : X → T A} (g : ∀ i, X → S i (a i))
    (hf : ∀ x, L.Rep (fun i => g i x) (f x))
    (h : ∀ᶠ i in u, DyadicMix t (g i) k) : DyadicMix t f k :=
  ultra L (Xi := fun _ => X) (fun _ => id) (fun _ => t)
    (fun _ _ => tendsto_const_nhds) g hf h

end OAI.NumberTheory.Langlands.LMS.DyadicMix
