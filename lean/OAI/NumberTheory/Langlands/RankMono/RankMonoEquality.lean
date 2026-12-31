module

public import OAI.NumberTheory.Langlands.RankMono.RankMonoScoreSpace
import OAI.NumberTheory.Langlands.Score.PairLayer

/-!
# Equality case of pairing monotonicity

Equality holds exactly when all pairwise intersections between cuts are preserved.
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped OAI.NumberTheory.Langlands.RankMetric

namespace OAI.NumberTheory.Langlands.RankMono

-- Equality in the layer integral comparison. Both integrands have been
-- centered by subtracting the same (not individually integrable) layer.
private theorem equality_layers {u v a b c : ℝ → ℝ} {r : ℝ}
    (hu : Integrable u) (hv : Integrable v)
    (hu' : ∀ t, r * u t = a t - c t) (hv' : ∀ t, v t = b t - c t)
    (hle : ∀ t, a t ≤ b t)
    (he : (∫ t, v t) = r * ∫ t, u t)
    (s : ℝ) : ∃ᶠ t in 𝓝[<] s, a t = b t := by
  have hn (t : ℝ) : 0 ≤ v t - r * u t :=
    sub_nonneg.mpr (by rw [hu', hv']; exact sub_le_sub (hle t) le_rfl)
  have hae := (integral_eq_zero_iff_of_nonneg hn (hv.sub (hu.const_mul r))).mp (by
    rw [integral_sub hv (hu.const_mul r), integral_const_mul, he, sub_self])
  intro h
  obtain ⟨t, ht, hs⟩ := (nhdsLT_basis s).mem_iff.mp h
  have hpos : 0 < volume (Set.Ioo t s) := by simp [ht]
  refine hpos.ne' (measure_mono_null ?_ (ae_iff.mp hae))
  intro x hx heq
  apply hs hx
  change v x - r * u x = 0 at heq
  rw [hu', hv', sub_eq_zero, sub_left_inj] at heq
  exact heq.symm

variable {L M : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M]
  (f : RankMono L M) {F G : Score L}

omit [CutOK M] in
private theorem exact_of_frequently {x : L} {t : ℝ}
    (h : ∃ᶠ s in 𝓝[<] t, f (x ⊓ F.ge s) = f x ⊓ f (F.ge s)) :
    f (x ⊓ F.ge t) = f x ⊓ f (F.ge t) := by
  let := Ranked.metricSpace L
  let := Ranked.metricSpace M
  have ht := F.tendsto_ge_left t
  exact tendsto_nhds_unique_of_frequently_eq
    ((f.continuous.tendsto _).comp (tendsto_const_nhds.inf_nhds ht))
    (tendsto_const_nhds.inf_nhds ((f.continuous.tendsto _).comp ht)) h

theorem exact_of_pair_ind (hF : F.L1) {x : L}
    (he : (f.mapScore F).pair (.ind (f x)) = f.scale * F.pair (.ind x)) (s : ℝ) :
    f (F.ge s ⊓ x) = f (F.ge s) ⊓ f x := by
  rw [inf_comm _ x, inf_comm _ (f x)]
  obtain ⟨hu, eu⟩ := Score.pair_ind_by_layer hF x
  obtain ⟨hv, ev⟩ := Score.pair_ind_by_layer (f.l1_mapScore hF) (f x)
  rw [eu, ev] at he
  have hl (t : ℝ) : f (x ⊓ F.ge t) ≤ f x ⊓ f (F.ge t) :=
    le_inf (f.monotone inf_le_left) (f.monotone inf_le_right)
  have h : ∃ᶠ t in 𝓝[<] s, rk (f (x ⊓ F.ge t)) = rk (f x ⊓ f (F.ge t)) := by
    refine equality_layers (c := fun t => if t ≤ 0 then rk (f x) else 0)
      hu hv (fun t => ?_) (fun _ => rfl) (fun t => rk_mono (hl t)) he s
    rw [mul_sub, mul_ite, mul_zero, rk_apply, rk_apply]
  exact f.exact_of_frequently (h.mono (fun t ht => eq_of_le_of_rk_ge (hl t) ht.ge))

theorem pair_mapScore_iff (hF : F.L2) (hG : G.L2) :
    (f.mapScore F).pair (f.mapScore G) = f.scale * F.pair G ↔
    ∀ s t, f (F.ge s ⊓ G.ge t) = f (F.ge s) ⊓ f (G.ge t) := by
  refine ⟨?_, f.pair_mapScore⟩
  intro he s t
  obtain ⟨hu, eu⟩ := hF.pair_by_layer hG
  obtain ⟨hv, ev⟩ := (f.l2_mapScore hF).pair_by_layer (f.l2_mapScore hG)
  rw [eu, ev] at he
  have h : ∃ᶠ z in 𝓝[<] t,
      f.scale * F.pair (.ind (G.ge z)) = (f.mapScore F).pair (.ind (f (G.ge z))) := by
    refine equality_layers (c := fun z => if z ≤ 0 then (f.mapScore F).mean else 0)
      hu hv (fun z => ?_) (fun _ => rfl) (fun z => f.pair_ind_le hF.l1 _) he t
    rw [Score.pairLayer, mul_sub, mul_ite, mul_zero, mean_mapScore]
  exact f.exact_of_frequently (h.mono (fun _ hz => f.exact_of_pair_ind hF.l1 hz.symm s))

theorem mapScore2_add_of_pair {F G : Score2 L}
    (he : (f.mapScore2 F).pair (f.mapScore2 G) = f.scale * F.pair G) :
    f.mapScore2 (F + G) = f.mapScore2 F + f.mapScore2 G :=
  f.mapScore2_add _ _ ((f.pair_mapScore_iff F.l2 G.l2).mp he)

end OAI.NumberTheory.Langlands.RankMono
