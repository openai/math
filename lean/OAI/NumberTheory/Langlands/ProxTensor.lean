module

public import OAI.NumberTheory.Langlands.ProxDefs
public import OAI.NumberTheory.Langlands.ScoreTensorSpace
import OAI.NumberTheory.Langlands.Degree.Prox
import OAI.NumberTheory.Langlands.IndepPair.ScoreTensorMoments
import OAI.NumberTheory.Langlands.Score2.ScoreGeneration
import OAI.NumberTheory.Langlands.Score.ScoreFiniteOps
import OAI.NumberTheory.Langlands.Score.Bounds

/-!
# Tensor product via proximal points

If slopes commute with external tensor after paired tilts, then so do
proximal points, and costs obey the expected product formula.
-/

public section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands

lemma Score2.dense_finiteStep {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] :
    Dense {z : Score2 L | z.FiniteStep} := by
  refine dense_of_ind ?_ (fun _ ↦ subset_closure (Score.finiteStep_constant _)) ?_
  · intro x hx y hy t ht ht'
    rw [interp_eq x y ht ht']
    exact (Score.FiniteStep.scale hx _).add (Score.FiniteStep.scale hy _)
  · intro i r _
    rw [dilate_eq]
    exact subset_closure ((Score.finiteStep_ind i).scale r)

namespace IndepPair

open Geometry.Langlands

variable {L M N : Type*}
  [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M]
  [CompleteLattice N] [Ranked N] [CutOK N]
  (P : IndepPair L M N)
  {D : Degree L} {E : Degree M} {H : Degree N}

theorem proxAt_tensor_of_dense (hD : D.hn.L2) (hE : E.hn.L2) (hH : H.hn.L2)
    {s : Set (Score2 L × Score2 M)} (hd : Dense s)
    (htilt : ∀ x y, (x,y) ∈ s → (H + (P.tensor2 x y).degree).hn =
      P.tensor (D + x.degree).hn (E + y.degree).hn)
    {t : ℝ} (ht : 0 < t) (x : Score2 L) (y : Score2 M) :
    H.proxAt t (P.tensor2 x y) = P.tensor2 (D.proxAt t x) (E.proxAt t y) := by
  have h₁ : Continuous fun p : Score2 L × Score2 M ↦ H.proxAt 1 (P.tensor2 p.1 p.2) :=
    (H.lipschitz_proxAt hH one_pos).continuous.comp P.continuous_tensor2
  have hp : Continuous fun p : Score2 L × Score2 M ↦ (D.proxAt 1 p.1, E.proxAt 1 p.2) :=
    ((D.lipschitz_proxAt hD one_pos).continuous.comp continuous_fst).prodMk
      ((E.lipschitz_proxAt hE one_pos).continuous.comp continuous_snd)
  have h₂ := P.continuous_tensor2.comp hp
  change Continuous fun p : Score2 L × Score2 M ↦
      P.tensor2 (D.proxAt 1 p.1) (E.proxAt 1 p.2) at h₂
  rw [H.proxAt_from_one hH ht, D.proxAt_from_one hD ht, E.proxAt_from_one hE ht,
    tensor2_scale, ← P.tensor2_scale x y]
  apply congrArg (fun z : Score2 N ↦ z.scale t)
  let good : Set (Score2 L × Score2 M) :=
    {p | H.proxAt 1 (P.tensor2 p.1 p.2) = P.tensor2 (D.proxAt 1 p.1) (E.proxAt 1 p.2)}
  change (x.scale t⁻¹, y.scale t⁻¹) ∈ good
  have hc : IsClosed good := isClosed_eq h₁ h₂
  refine closure_minimal ?_ hc (hd (x.scale t⁻¹, y.scale t⁻¹))
  rintro ⟨u,v⟩ huv
  change H.proxAt 1 (P.tensor2 u v) = P.tensor2 (D.proxAt 1 u) (E.proxAt 1 v)
  apply Score2.toScore_injective
  rw [H.toScore_proxAt_one hH, htilt _ _ huv, toScore_tensor2,
    D.toScore_proxAt_one hD, E.toScore_proxAt_one hE]

private lemma sq_norm (x : Score2 L) (y : Score2 M) :
    dist (P.tensor2 x y) 0 ^ 2 =
      rk (⊤ : M) * dist x 0 ^ 2 + rk (⊤ : L) * dist y 0 ^ 2 + 2 * (x.mean * y.mean) := by
  simp_rw [← pairing_self, Score2.pairing_eq]
  exact P.pair_tensor_self x.l2 y.l2

lemma proxDrop_tensor (hD : D.hn.L2) (hE : E.hn.L2) {t : ℝ} (ht : 0 < t)
    (x : Score2 L) (y : Score2 M) :
    proxDrop t (P.tensor2 x y) (P.tensor2 (D.proxAt t x) (E.proxAt t y)) =
      rk (⊤ : M) * proxDrop t x (D.proxAt t x) + rk (⊤ : L) * proxDrop t y (E.proxAt t y) -
      (D.total * y.mean + E.total * x.mean + t * (D.total * E.total)) := by
  rw [proxDrop, sq_norm, sq_norm, D.mean_proxAt hD ht.le, E.mean_proxAt hE ht.le,
    proxDrop, proxDrop]
  field_simp
  ring

private lemma tendsto_total {f g : ℝ → EReal} {h : ℝ → ℝ} {u v : EReal} {w a b : ℝ}
    {l : Filter ℝ} (hf : Tendsto f l (𝓝 u)) (hg : Tendsto g l (𝓝 v)) (hh : Tendsto h l (𝓝 w))
    (hu : u ≠ ⊥) (hv : v ≠ ⊥) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Tendsto (fun t ↦ ↑a * f t + ↑b * g t - ↑(h t)) l (𝓝 (↑a * u + ↑b * v - ↑w)) := by
  have hf' := EReal.Tendsto.const_mul (a := ↑a) hf (by simp) (by simp)
  have hg' := EReal.Tendsto.const_mul (a := ↑b) hg (by simp) (by simp)
  have hu' : ↑a * u ≠ ⊥ :=
    (EReal.mul_ne_bot ..).mpr ⟨by simp, .inr hu, by simp, .inl (EReal.coe_nonneg.mpr ha)⟩
  have hv' : ↑b * v ≠ ⊥ :=
    (EReal.mul_ne_bot ..).mpr ⟨by simp, .inr hv, by simp, .inl (EReal.coe_nonneg.mpr hb)⟩
  have hk := (EReal.continuousAt_add (by exact .inr hv') (by exact .inl hu')).tendsto.comp
    (hf'.prodMk_nhds hg')
  simp only [sub_eq_add_neg]
  exact (EReal.continuousAt_add (by simp) (by simp)).tendsto.comp
    (hk.prodMk_nhds (EReal.tendsto_coe.mpr hh).neg)

theorem cost_tensor_of_proxAt (hD : D.hn.L2) (hE : E.hn.L2) (hH : H.hn.L2)
    (x : Score2 L) (y : Score2 M)
    (hp : ∀ t, 0 < t → H.proxAt t (P.tensor2 x y) = P.tensor2 (D.proxAt t x) (E.proxAt t y)) :
    H.cost (P.tensor2 x y) =
      ↑(rk (⊤ : M)) * D.cost x + ↑(rk (⊤ : L)) * E.cost y -
        ↑(D.total * y.mean + E.total * x.mean : ℝ) := by
  let c := D.total * y.mean + E.total * x.mean
  have ht : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hh : Tendsto (fun t ↦ c + t * (D.total * E.total)) (𝓝[>] 0) (𝓝 c) := by
    simpa only [zero_mul, add_zero] using (ht.mul_const (D.total * E.total)).const_add c
  refine tendsto_nhds_unique (H.tendsto_proxDrop hH _) ((tendsto_total
    (D.tendsto_proxDrop hD x) (E.tendsto_proxDrop hE y) hh
    (D.cost_ne_bot hD x) (E.cost_ne_bot hE y) (rk_nonneg _) (rk_nonneg _)).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [hp t ht, P.proxDrop_tensor hD hE ht]
  simp only [c, EReal.coe_sub, EReal.coe_add, EReal.coe_mul]

end IndepPair
end OAI.NumberTheory.Langlands
