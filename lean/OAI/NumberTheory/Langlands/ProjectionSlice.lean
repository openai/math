module

public import OAI.NumberTheory.Langlands.ArrayLens.ArrayProjection
public import OAI.NumberTheory.Langlands.RankedInterval
import OAI.NumberTheory.Langlands.Score.NormalizedLaw
import OAI.NumberTheory.Langlands.Score.PairLayer
import OAI.NumberTheory.Langlands.ScoreSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Projected scores satisfy a dual inequality on each slice
-/

public section

namespace OAI.NumberTheory.Langlands

open MeasureTheory _root_.Topology
open Filter hiding map_sup map_inf

namespace Score

variable {Λ : Type*} [CompleteLattice Λ] [Ranked Λ] [CutOK Λ] {F : Score Λ}

theorem pair_slice_cut (hf : F.L1) {a b : Λ} (h : a ≤ b) (x : RankIcc h) :
    (F.slice h).pair (.ind x) = F.pair (.ind x.val) - F.pair (.ind a) := by
  obtain ⟨i,e⟩ := pair_ind_by_layer hf x.val
  obtain ⟨j,f⟩ := pair_ind_by_layer hf a
  rw [(pair_ind_by_layer (hf.slice h) x).2, e, f, ← integral_sub i j]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  have u : rk (x ⊓ (F.slice h).ge t) = rk (x.val ⊓ F.ge t) - rk (a ⊓ F.ge t) := by
    have v := rk_sup_add_rk_inf (x.val ⊓ F.ge t) a
    rw [inf_comm _ a, ← inf_assoc, inf_eq_left.mpr x.lower] at v
    rw [ge_slice, RankIcc.rk_eq, RankIcc.val_inf, RankIcc.val_cut,
      ← inf_sup_assoc_of_le _ x.lower, inf_comm _ b, ← inf_assoc,
      inf_eq_left.mpr x.upper]
    linarith
  rw [u, RankIcc.rk_eq]
  split <;> ring

theorem pair_ge_lim (hf : F.L1) (P : Score Λ) {s : ℕ → ℝ} {t}
    (hs : Tendsto s atTop (𝓝 t)) (hle : ∀ᶠ i in atTop, s i ≤ t) :
    Tendsto (fun i => F.pair (.ind (P.ge (s i)))) atTop (𝓝 (F.pair (.ind (P.ge t)))) := by
  have a := F.realizes_fst P
  have b := F.realizes_snd P
  let S (z : ℝ) := {p : ℝ × ℝ | z ≤ p.2}
  have hm (z) : MeasurableSet (S z) := measurableSet_le measurable_const measurable_snd
  have e (z) : F.pair (.ind (P.ge z)) =
      ∫ p, (S z).indicator Prod.fst p ∂(F.pairGrid P).law := by
    rw [integral_indicator (hm _), ← b.cut_ge z]
    exact a.pair_ind (b.event_ge z)
  simp only [e]
  have ha := (a.integrable hf)
  refine tendsto_integral_of_dominated_convergence _
    (fun i => (ha.indicator (hm _)).aestronglyMeasurable)
    ha.norm (fun i => .of_forall fun p => ?_) (.of_forall fun p => ?_)
  · by_cases h : p ∈ S (s i) <;> simp [h]
  · apply tendsto_const_nhds.congr'
    by_cases h : t ≤ p.2
    · filter_upwards [hle] with i hi
      simp [S, h, hi.trans h]
    · filter_upwards [hs.eventually (lt_mem_nhds (not_le.mp h))] with i hi
      have h' : ¬ s i ≤ p.2 := not_le.mpr hi
      simp [S,h,h']

end Score

namespace ArrayLens

open Score

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] [QLinear C]
  {E : C} {I : Type*} [Finite I] {G : Type*} [Group G] {φ : G →* MatIso I I}
  {F P Q : Score (Sb (copies I E))}

private theorem fixed_cut (hp : Frozen φ P) (s : ℝ) (g : G) :
    (φ g).onCut (P.ge s) = P.ge s := by
  rw [← MatIso.ge_act, hp g]

namespace Projects

variable (h : Projects φ F P)
include h

private theorem pol (hq : Q.L2) (hg : Frozen φ Q) :
    F.pair Q ≤ P.pair Q + (F.pair P - P.pair P) := by
  have := mul_le_mul_of_nonneg_left (h.pyth hq hg)
    (rk_nonneg (⊤ : Sb (copies I E)))
  rw [mul_add, rk_mul_nd2_sq, rk_mul_nd2_sq, rk_mul_nd2_sq,
    d2_sq h.source h.l2, d2_sq h.l2 hq, d2_sq h.source hq] at this
  linarith

theorem pair_eq : F.pair P = P.pair P := by
  have aux (a : ℝ) :=
    h.pol (h.l2.scale a) (fun g => by rw [MatIso.act_scale, h.fixed g])
  have i := aux 0
  have j := aux 2
  rw [pair_scale _ _ le_rfl, pair_scale _ _ le_rfl] at i
  rw [pair_scale _ _ (by norm_num), pair_scale _ _ (by norm_num)] at j
  linarith

theorem pair_le (hq : Q.L2) (hg : Frozen φ Q) : F.pair Q ≤ P.pair Q := by
  simpa [h.pair_eq] using h.pol hq hg

theorem mean_eq : F.mean = P.mean := by
  have aux (a) : F.mean * a ≤ P.mean * a := by
    rw [← pair_constant, ← pair_constant]
    exact h.pair_le (bounded_constant a).l2 (fun g => by simp [MatIso.act])
  linarith [aux 1, aux (-1)]

private theorem cut_le (x : Sb (copies I E)) (hx : ∀ g, (φ g).onCut x = x) :
    F.pair (.ind x) ≤ P.pair (.ind x) :=
  h.pair_le (bounded_ind _).l2 fun g => by
    rw [MatIso.act, RankHom.mapScore_ind]
    exact congrArg ind (hx g)

private theorem cut_ae :
    ∀ᵐ t ∂volume, F.pair (.ind (P.ge t)) = P.pair (.ind (P.ge t)) := by
  obtain ⟨i,e⟩ := h.source.pair_by_layer h.l2
  obtain ⟨j,f⟩ := h.l2.pair_by_layer h.l2
  have le : 0 ≤ P.pairLayer P - F.pairLayer P := fun t => sub_nonneg.mpr (by
    unfold pairLayer
    rw [h.mean_eq]
    exact sub_le_sub (h.cut_le _ (fixed_cut h.fixed t)) le_rfl)
  have z : ∫ t, (P.pairLayer P - F.pairLayer P) t = 0 := by
    rw [integral_sub' j i, ← f, ← e, h.pair_eq, sub_self]
  filter_upwards [(integral_eq_zero_iff_of_nonneg le (j.sub i)).mp z] with t ht
  simp only [Pi.sub_apply, pairLayer, Pi.zero_apply, h.mean_eq] at ht
  linarith

omit h in
private theorem freq_left (t : ℝ) {p : ℝ → Prop} (hp : ∀ᵐ z ∂volume, p z) :
    ∃ᶠ z in 𝓝[<] t, p z := by
  intro no
  obtain ⟨a,ha,e⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp no
  have z := measure_mono_null e (ae_iff.mp hp)
  change a < t at ha
  simp [ha.not_ge] at z

theorem cut_eq (t : ℝ) :
    F.pair (.ind (P.ge t)) = P.pair (.ind (P.ge t)) := by
  obtain ⟨s,hs,hg⟩ := frequently_iff_seq_forall.mp (freq_left t h.cut_ae)
  obtain ⟨hs,hl⟩ := tendsto_nhdsWithin_iff.mp hs
  have hle : ∀ᶠ i in atTop, s i ≤ t := hl.mono fun i hi => le_of_lt hi
  exact tendsto_nhds_unique (pair_ge_lim h.source.l1 P hs hle)
    ((pair_ge_lim h.l2.l1 P hs hle).congr fun i => (hg i).symm)

theorem slice_projection {a b : Sb (copies I E)} (hab : a ≤ b)
    (ha : ∃ t, P.ge t = a) (hb : ∃ t, P.ge t = b) (hq : Q.L2) (hg : Frozen φ Q) :
    (F.slice hab).mean = (P.slice hab).mean ∧
      (F.slice hab).pair (Q.slice hab) ≤ (P.slice hab).pair (Q.slice hab) := by
  obtain ⟨s,rfl⟩ := ha
  obtain ⟨t,rfl⟩ := hb
  have m : (F.slice hab).mean = (P.slice hab).mean := by
    rw [mean_slice h.source.l1, mean_slice h.l2.l1, h.cut_eq, h.cut_eq]
  obtain ⟨i,e⟩ := (h.source.slice hab).pair_by_layer (hq.slice hab)
  obtain ⟨j,f⟩ := (h.l2.slice hab).pair_by_layer (hq.slice hab)
  refine ⟨m, ?_⟩
  rw [e,f]
  refine integral_mono i j fun z => ?_
  unfold pairLayer
  rw [m, pair_slice_cut h.source.l1, pair_slice_cut h.l2.l1, h.cut_eq]
  refine sub_le_sub (sub_le_sub (h.cut_le _ fun g => ?_) le_rfl) le_rfl
  rw [ge_slice, RankIcc.val_cut]
  let k := ((φ g).iso E).rankHom
  change k _ = _
  rw [map_sup, map_inf]
  change (φ g).onCut _ ⊓ (φ g).onCut _ ⊔ (φ g).onCut _ = _
  rw [fixed_cut hg, fixed_cut h.fixed, fixed_cut h.fixed]

end OAI.NumberTheory.Langlands.ArrayLens.Projects
