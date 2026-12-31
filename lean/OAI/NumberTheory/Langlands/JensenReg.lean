module

public import OAI.NumberTheory.Langlands.Jensen.Curve
public import OAI.NumberTheory.Langlands.BLine.HarmBasic
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.BTMetric

/-!
# Regularity on curves for metric families
-/

public section

namespace OAI.NumberTheory.Langlands.Jensen.RegOn

open BLine Set Topology Filter
open scoped NNReal

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] {U V : Set (BLine K)}
variable {X Y : Type*} [MetricSpace X] [Zero X] [MetricSpace Y] [Zero Y] {x x' : K → X} {y : K → Y}

theorem const (a : X) : RegOn U (fun _ => a) where
  cont _ _ := continuousAt_const
  bounded _ _ := ⟨_, Eventually.of_forall fun _ => le_rfl⟩

theorem mono (hx : RegOn U x) (h : V ⊆ U) : RegOn V x :=
  ⟨fun _ hz => hx.cont _ (h hz), fun _ hp => hx.bounded _ (h hp)⟩

theorem of_cover (h : ∀ p ∈ U, ∃ V, p ∈ V ∧ RegOn V x) : RegOn U x where
  cont z hz := by
    obtain ⟨_, hv, h'⟩ := h _ hz
    exact h'.cont z hv
  bounded p hp := by
    obtain ⟨_, hv, h'⟩ := h p hp
    exact h'.bounded p hv

theorem congr (hx : RegOn U x) (h : ∀ p ∈ U, x' =ᶠ[p.cn] x) : RegOn U x' where
  cont z hz := (hx.cont z hz).congr (by simpa only [cn_pt] using (h _ hz).symm)
  bounded p hp := by
    obtain ⟨M, hm⟩ := hx.bounded p hp
    use M
    filter_upwards [h p hp, hm] with z hz using hz ▸ id

theorem bounded_of_compact (hx : RegOn U x) (hc : IsCompact U) :
    ∃ M, ∀ z, pt z ∈ U → dist (x z) 0 ≤ M := by
  let W (M : ℝ) := {p : BLine K | ∀ᶠ z in p.cn, dist (x z) 0 ≤ M}
  have mono : Monotone W := by
    intro a b h p hp
    exact (show ∀ᶠ z in p.cn, dist (x z) 0 ≤ a from hp).mono fun _ hz => hz.trans h
  obtain ⟨M, hM⟩ := hc.elim_directed_cover W
    (fun _ => isOpen_iff_mem_nhds.mpr fun _ hp => eventually_cn hp)
    (fun _ hp => mem_iUnion.mpr (hx.bounded _ hp)) mono.directed_le
  refine ⟨M, fun z hz => ?_⟩
  have h : ∀ᶠ t in (pt z).cn, dist (x t) 0 ≤ M := hM hz
  rw [cn_pt] at h
  exact h.self_of_nhds

theorem prodMk (hx : RegOn U x) (hy : RegOn U y) : RegOn U (fun z => (x z, y z)) where
  cont z hz := (hx.cont z hz).prodMk_nhds (hy.cont z hz)
  bounded p hp := by
    obtain ⟨a, ha⟩ := hx.bounded p hp
    obtain ⟨b, hb⟩ := hy.bounded p hp
    exact ⟨max a b, (ha.and hb).mono fun z h => max_le_max h.1 h.2⟩

theorem map (hx : RegOn U x) {f : X → Y} {c : ℝ≥0} (hf : LipschitzWith c f) :
    RegOn U (fun z => f (x z)) where
  cont z hz := hf.continuous.continuousAt.comp (hx.cont z hz)
  bounded p hp := by
    obtain ⟨a, ha⟩ := hx.bounded p hp
    use ↑c * a + dist (f 0) 0
    filter_upwards [ha] with z hz
    exact (dist_triangle _ (f 0) _).trans (add_le_add ((hf.dist_le_mul _ _).trans
      (mul_le_mul_of_nonneg_left hz c.2)) le_rfl)

theorem of_approx
    (h : ∀ p ∈ U, ∀ ε > 0, ∃ v, RegOn {p} v ∧ ∀ᶠ z in p.cn, dist (x z) (v z) ≤ ε) :
    RegOn U x where
  cont z hz := by
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε he
    have he' : 0 < ε/3 := by positivity
    obtain ⟨v,hv,h⟩ := h _ hz _ he'
    rw [cn_pt] at h
    filter_upwards [h, Metric.tendsto_nhds.mp (hv.cont z rfl) _ he'] with w hs ht
    linarith only [dist_triangle (x w) (v w) (x z), dist_triangle (v w) (v z) (x z),
      dist_comm (v z) (x z), hs, ht, h.self_of_nhds]
  bounded p hp := by
    obtain ⟨v,hv,h⟩ := h p hp 1 one_pos
    obtain ⟨a,ha⟩ := hv.bounded p rfl
    use 1 + a
    filter_upwards [h, ha] with z hs ht using
      (dist_triangle _ (v z) _).trans (add_le_add hs ht)

theorem _root_.OAI.NumberTheory.Langlands.BLine.HarmOn.regOn [IsAlgClosed K] {f : K → ℝ} (hf : HarmOn U f) :
    RegOn U f where
  cont z hz := by
    have h := hf _ hz
    simpa only [ContinuousAt, cn_pt, h.extend_pt] using h.tendsto
  bounded p hp :=
    ⟨_, (((hf p hp).tendsto.dist tendsto_const_nhds).eventually
      (ge_mem_nhds (lt_add_one _)))⟩

section BT
variable [Lattice X] [Ranked X] [BT X] [BTMetric X]

theorem shift (hx : RegOn U x) {f} (hf : RegOn U f) :
    RegOn U (fun z => BT.shift (x z) (f z)) :=
  (hx.prodMk hf).map BTMetric.lipschitz_shift

theorem sup (hx : RegOn U x) (hy : RegOn U x') : RegOn U (fun z => x z ⊔ x' z) :=
  (hx.prodMk hy).map BTMetric.lipschitz_sup

theorem inf (hx : RegOn U x) (hy : RegOn U x') : RegOn U (fun z => x z ⊓ x' z) :=
  (hx.prodMk hy).map BTMetric.lipschitz_inf

end BT

variable {C : Ac} [Tensor C] [Rows C] {S : LMS C} {A B : Row C}
  {a : K → S A} {b : K → S B}

theorem act (ha : RegOn U a) (e : A.Iso B) : RegOn U (fun z => S.act e (a z)) :=
  ha.map (S.isometry_act e).lipschitzWith

theorem sum (ha : RegOn U a) (hb : RegOn U b) (h : A.Same B) :
    RegOn U (fun z => S.sum h (a z) (b z)) :=
  (ha.prodMk hb).map (S.lipschitz_sum h)

theorem mul (ha : RegOn U a) (hb : RegOn U b) :
    RegOn U (fun z => S.mul (a z) (b z)) :=
  (ha.prodMk hb).map (S.lipschitz_mul A B)

end OAI.NumberTheory.Langlands.Jensen.RegOn
