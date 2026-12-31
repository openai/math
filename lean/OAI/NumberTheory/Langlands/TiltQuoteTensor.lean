module

public import OAI.NumberTheory.Langlands.Degree.TiltQuote
public import OAI.NumberTheory.Langlands.ScoreTensorSpace
import OAI.NumberTheory.Langlands.BinStep
import OAI.NumberTheory.Langlands.Score.Bounds
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.ScoreComplete
import OAI.NumberTheory.Langlands.Score.Concavity
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Tensor rule for signed layer costs via tilted HN

Breadth: no finiteness assumptions or L² assumptions on slopes.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Degree MeasureTheory Filter _root_.Topology

variable {L M N : Type*}
  [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M]
  [CompleteLattice N] [Ranked N] [CutOK N]
  (P : IndepPair L M N)
  {D : Degree L} {E : Degree M} {H : Degree N}
  {F X : Score L} {G Y : Score M}

namespace IndepPair


private lemma pair_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {x f : α → ℝ} {y g : β → ℝ}
    (hx : Integrable x μ) (hf : Integrable f μ) (hy : Integrable y ν) (hg : Integrable g ν)
    (hxf : Integrable (fun s => x s * f s) μ) (hyg : Integrable (fun t => y t * g t) ν) :
    (∫ p, (x p.1 + y p.2) * (f p.1 + g p.2) ∂μ.prod ν) =
      (∫ s, x s * f s ∂μ) * ν.real Set.univ + (∫ t, y t * g t ∂ν) * μ.real Set.univ +
      ((∫ s, x s ∂μ) * (∫ t, g t ∂ν) + (∫ t, y t ∂ν) * (∫ s, f s ∂μ)) := by
  have eq (p : α × β) :
      (x p.1 + y p.2) * (f p.1 + g p.2) =
        x p.1 * f p.1 + y p.2 * g p.2 + (x p.1 * g p.2 + f p.1 * y p.2) := by ring
  simp_rw [eq]
  have a := hxf.comp_fst ν
  have b := hyg.comp_snd μ
  have c := hx.mul_prod hg
  have d := hf.mul_prod hy
  have ab : Integrable (fun p => x p.1 * f p.1 + y p.2 * g p.2) (μ.prod ν) := a.add b
  have cd : Integrable (fun p => x p.1 * g p.2 + f p.1 * y p.2) (μ.prod ν) := c.add d
  rw [integral_add ab cd, integral_add a b, integral_add c d,
    integral_fun_fst (f := fun s => x s * f s),
    integral_fun_snd (f := fun t => y t * g t), integral_prod_mul, integral_prod_mul]
  simp [mul_comm]


lemma pair_tensor_bounded (hx : X.L1) (hy : Y.L1) (hf : F.Bounded) (hg : G.Bounded) :
    (P.tensor X Y).pair (P.tensor F G) =
      X.pair F * rk (⊤ : M) + Y.pair G * rk (⊤ : L) +
      (X.mean * G.mean + Y.mean * F.mean) := by
  have rx := X.realizes_fst F
  have rf := X.realizes_snd F
  have ry := Y.realizes_fst G
  have rg := Y.realizes_snd G
  rw [(rx.tensor P ry).pair (rf.tensor P rg), law_tensorGrid,
    rx.pair rf, ry.pair rg, rx.mean, rg.mean, ry.mean, rf.mean,
    pair_prod (rx.integrable hx) (rf.integrable hf.l2.l1)
      (ry.integrable hy) (rg.integrable hg.l2.l1)
      (rx.integrable_mul_right rf hx hf) (ry.integrable_mul_right rg hy hg)]
  simp

lemma tiltQuote_tensor
    (ht : (H + (P.tensor X Y).degree).hn =
      P.tensor (D + X.degree).hn (E + Y.degree).hn)
    (hx : X.L1) (hy : Y.L1) (hf : F.Bounded) (hg : G.Bounded) :
    H.tiltQuote (P.tensor F G) (P.tensor X Y) =
      D.tiltQuote F X * rk (⊤ : M) + E.tiltQuote G Y * rk (⊤ : L) +
      (D.total * G.mean + E.total * F.mean) := by
  unfold tiltQuote
  rw [ht, pair_tensor_bounded _ (hn_l1 _) (hn_l1 _) hf hg, pair_tensor_bounded _ hx hy hf hg,
    mean_hn, mean_hn, total_add, total_add, Score.degree_total hx, Score.degree_total hy]
  ring

end IndepPair

lemma Score.exists_finite_tilts (hf : F.L2) :
    ∃ X : ℝ → Score L, (∀ t, (X t).FiniteStep) ∧
      Tendsto (fun t => (X t).d2 (F.scale t)) atTop (𝓝 0) := by
  have k (t : ℝ) := (F.scale t).tendsto_d2_binStep (hf.scale t)
  choose n hn using fun t =>
    ((k t).eventually (ge_mem_nhds (by positivity : 0 < (max t 1)⁻¹))).exists
  refine ⟨_, fun t => (F.scale t).finiteStep_binStep (n t), ?_⟩
  exact squeeze_zero (fun _ => d2_nonneg ..) hn
    (tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun t => le_max_left t 1) tendsto_id))

lemma Degree.tendsto_tiltQuote₂ (D : Degree L) (hf : F.Bounded)
    {X : ℝ → Score L} (hx : ∀ t, (X t).L2)
    (he : Tendsto (fun t => (X t).d2 (F.scale t)) atTop (𝓝 0)) :
    Tendsto (fun t => (D.tiltQuote F (X t) : EReal)) atTop (𝓝 (D.lovasz F)) := by
  refine D.tendsto_tiltQuote hf (fun t => (hx t).l1) tendsto_id ?_
  apply squeeze_zero _ (fun t => Score.d1_le_sqrt_mul_d2 (hx t) (hf.l2.scale t))
  · simpa using he.const_mul (√(rk (⊤ : L)))
  · intro t; unfold Score.d1
    exact integral_nonneg fun _ => abs_nonneg _

private lemma add_limit {f g : ℝ → EReal} {a b : EReal}
    (ha : a ≠ ⊤) (hb : b ≠ ⊤)
    (hf : Tendsto f atTop (𝓝 a)) (hg : Tendsto g atTop (𝓝 b)) :
    Tendsto (fun t => f t + g t) atTop (𝓝 (a + b)) :=
  (EReal.continuousAt_add (p := (a,b)) (.inl ha) (.inr hb)).tendsto.comp (hf.prodMk_nhds hg)

private lemma mul_ne_top {a : EReal} {b : ℝ} (ha : a ≠ ⊤) (hb : 0 ≤ b) : a * ↑b ≠ ⊤ :=
  (EReal.mul_ne_top ..).mpr
    ⟨.inr (by exact_mod_cast hb),.inr (EReal.coe_ne_bot _),.inl ha,.inr (EReal.coe_ne_top _)⟩

private lemma mul_limit {f : ℝ → EReal} {a : EReal}
    (hf : Tendsto f atTop (𝓝 a)) (r : ℝ) :
    Tendsto (fun t => f t * ↑r) atTop (𝓝 (a * ↑r)) :=
  EReal.Tendsto.mul_const hf (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))

/-- Product rule for signed heights (degree sign). -/
lemma IndepPair.lovasz_tensor_bounded
    (ht : ∀ {X : Score L} {Y : Score M}, X.FiniteStep → Y.FiniteStep →
      (H + (P.tensor X Y).degree).hn = P.tensor (D + X.degree).hn (E + Y.degree).hn)
    (hf : F.Bounded) (hg : G.Bounded) :
    H.lovasz (P.tensor F G) =
      D.lovasz F * ↑(rk (⊤ : M)) + E.lovasz G * ↑(rk (⊤ : L)) +
      ↑(D.total * G.mean + E.total * F.mean) := by
  obtain ⟨X,hX,tx⟩ := Score.exists_finite_tilts hf.l2
  obtain ⟨Y,hY,ty⟩ := Score.exists_finite_tilts hg.l2
  have hx t := (hX t).bounded.l2
  have hy t := (hY t).bounded.l2
  have h1 := mul_limit (D.tendsto_tiltQuote₂ hf hx tx) (rk (⊤ : M))
  have h2 := mul_limit (E.tendsto_tiltQuote₂ hg hy ty) (rk (⊤ : L))
  have n1 := mul_ne_top (D.admissible_of_bounded hf).lovasz_ne_top (rk_nonneg (⊤ : M))
  have n2 := mul_ne_top (E.admissible_of_bounded hg).lovasz_ne_top (rk_nonneg (⊤ : L))
  refine Eq.symm (tendsto_nhds_unique
    (add_limit (EReal.add_ne_top n1 n2) (EReal.coe_ne_top _) (add_limit n1 n2 h1 h2)
      tendsto_const_nhds)
    ((H.tendsto_tiltQuote₂ (hf.tensor P hg) (fun t => (hx t).tensor P (hy t)) ?_).congr ?_))
  · simp_rw [← P.tensor_scale]
    have k := (tx.const_mul (√(rk (⊤ : M)))).add (ty.const_mul (√(rk (⊤ : L))))
    simp only [mul_zero, add_zero] at k
    refine squeeze_zero (fun t => Score.d2_nonneg ..) (fun t => ?_) k
    rw [← P.d2_tensor_left (X t) (Y t), ← P.d2_tensor_right (F.scale t)]
    exact Score.d2_triangle ((hx t).tensor P (hy t)) ((hf.l2.scale t).tensor P (hy t))
      ((hf.l2.scale t).tensor P (hg.l2.scale t))
  · intro t
    rw [P.tiltQuote_tensor (ht (hX t) (hY t)) (hx t).l1 (hy t).l1 hf hg]
    simp

end OAI.NumberTheory.Langlands
