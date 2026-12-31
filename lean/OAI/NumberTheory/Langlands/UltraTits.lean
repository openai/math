module

public import OAI.NumberTheory.Langlands.UltraCAT0
public import OAI.NumberTheory.Langlands.Tits.TitsDefs
import OAI.NumberTheory.Langlands.CAT0BusemannCocycles
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Analysis.Normed.Field.Basic

/-!
# Directions of pointed ultralimits

Bounded directions induce directions of the ultralimit by taking limits of their rays at
each time. Speed passes to the limit; Tits distance may only decrease. Busemann increments,
scaled quadratically, pass to the limit.
-/

@[expose] public section

noncomputable section
open Filter Topology NNReal

namespace OAI.NumberTheory.Langlands

variable {ι : Type*} {u : Ultrafilter ι} {s : ι → ℝ≥0}
  {X : ι → Type*} [∀ i, MetricSpace (X i)] {o x y : ∀ i, X i}

namespace XUL

variable [∀ i, Zero (X i)] {Y : Type*} [MetricSpace Y] [Zero Y]
  {L : XUL u s X Y} {p q : Y}
  {ξ : ∀ i, Tits (X i)} {η : Tits Y}

/-- Pointwise ultralimit of rays. -/
def TitsRep (L : XUL u s X Y) (ξ : ∀ i, Tits (X i)) (η : Tits Y) : Prop :=
  ∀ ⦃x : ∀ i, X i⦄ ⦃p : Y⦄, L.Rep x p → ∀ t, L.Rep (fun i ↦ (ξ i).ray (x i) t) (η.ray p t)

def titsLim (L : XUL u s X Y) (ξ : ∀ i, Tits (X i)) : Tits Y :=
  Classical.epsilon (L.TitsRep ξ)

lemma TitsRep.unique (h : L.TitsRep ξ η) {η' : Tits Y} (h' : L.TitsRep ξ η') : η = η' := by
  ext p t
  exact (h (L.rep_seq p) t).unique (h' (L.rep_seq p) t)

lemma TitsRep.speed (h : L.TitsRep ξ η) :
    Tendsto (fun i ↦ s i * dist (ξ i) 0) u (𝓝 (dist η 0)) := by
  simpa only [Pi.zero_apply, Tits.dist_ray_base _ _ zero_le_one, one_mul] using
    (h L.zero 1).dist L.zero

lemma TitsRep.bound (h : L.TitsRep ξ η) : UltraBound u s 0 ξ := UltraBound.of_tendsto h.speed

lemma titsRep_lim (L : XUL u s X Y) (h : UltraBound u s 0 ξ) :
    L.TitsRep ξ (L.titsLim ξ) := by
  obtain ⟨v, hv⟩ := h.exists_tendsto
  simp only [Pi.zero_apply] at hv
  have he (p : Y) (t : ℝ) :
      ∃ r, L.Rep (fun i ↦ (ξ i).ray (L.seq p i) t) r := by
    rcases le_total t 0 with ht | ht
    · exact ⟨p, by simpa [Tits.ray_nonpos _ _ ht] using L.rep_seq p⟩
    refine L.exists_lim ((L.rep_seq p).bound.trans (UltraBound.of_tendsto
      ((hv.const_mul t).congr fun i ↦ ?_)))
    rw [Tits.dist_ray_base _ _ ht]
    ring
  choose g hg using he
  have hn (p : Y) {t : ℝ} (ht : t ≤ 0) : g p t = p := by
    apply (hg p t).unique
    simpa only [Tits.ray_nonpos _ _ ht] using L.rep_seq p
  have hl (p q : Y) (t : ℝ) : dist (g p t) (g q t) ≤ dist p q :=
    le_of_tendsto_of_tendsto' ((hg p t).dist (hg q t)) ((L.rep_seq p).dist (L.rep_seq q))
      (fun i ↦ mul_le_mul_of_nonneg_left (Tits.ray_dist_le ..) (s i).coe_nonneg)
  have hd (p : Y) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      dist (g p a) (g p b) = |a - b| * v := by
    refine tendsto_nhds_unique ((hg p a).dist (hg p b)) ((hv.const_mul _).congr fun i ↦ ?_)
    rw [Tits.dist_ray _ _ ha hb]
    ring
  have hv0 : 0 ≤ v := ge_of_tendsto' hv (fun _ ↦ by positivity)
  apply Classical.epsilon_spec
  refine ⟨⟨g, hn, hl, v, hv0, hd⟩, ?_⟩
  intro x p hx t
  rw [(hg p t).rep_iff]
  refine squeeze_zero (fun _ ↦ by positivity) (fun i ↦ ?_) ((hx.eq_iff (L.rep_seq p)).mp rfl)
  exact mul_le_mul_of_nonneg_left (Tits.ray_dist_le ..) (s i).coe_nonneg

lemma TitsRep.lim_eq (h : L.TitsRep ξ η) : L.titsLim ξ = η :=
  (L.titsRep_lim h.bound).unique h

lemma TitsRep.ray (h : L.TitsRep ξ η) (hx : L.Rep x p) {a : ι → ℝ} {t : ℝ}
    (ha : Tendsto a u (𝓝 t)) :
    L.Rep (fun i ↦ (ξ i).ray (x i) (a i)) (η.ray p t) := by
  rw [(h hx t).rep_iff]
  have h' := (((ha.max (tendsto_const_nhds (x := 0))).sub_const (max t 0)).abs).mul h.speed
  rw [sub_self, abs_zero, zero_mul] at h'
  refine h'.congr fun i ↦ ?_
  rw [Tits.dist_ray_clamp]
  ring

lemma TitsRep.dist_le (h : L.TitsRep ξ η) {ξ' : ∀ i, Tits (X i)} {η' : Tits Y}
    (h' : L.TitsRep ξ' η') {d : ℝ}
    (hd : Tendsto (fun i ↦ s i * dist (ξ i) (ξ' i)) u (𝓝 d)) :
    dist η η' ≤ d := by
  refine Tits.dist_le d (ge_of_tendsto' hd fun _ ↦ by positivity) fun p t ht ↦ ?_
  refine le_of_tendsto_of_tendsto'
    ((h (L.rep_seq p) t).dist (h' (L.rep_seq p) t)) (hd.const_mul t) fun i ↦ ?_
  rw [mul_left_comm t]
  exact mul_le_mul_of_nonneg_left (Tits.dist_ray_le _ _ _ ht.le) (s i).coe_nonneg

lemma titsRep_of_base [CAT0 Y] (hx : L.Rep x p)
    (h : ∀ t, 0 ≤ t → L.Rep (fun i ↦ (ξ i).ray (x i) t) (η.ray p t)) :
    L.TitsRep ξ η := by
  have hs := (h 1 zero_le_one).dist hx
  simp only [Tits.dist_ray_base _ _ zero_le_one, one_mul] at hs
  have hb : UltraBound u s 0 ξ := UltraBound.of_tendsto hs
  have h0 := L.titsRep_lim hb
  have he : L.titsLim ξ = η := Tits.unique p fun t ht ↦ (h0 hx t).unique (h t ht)
  rwa [← he]

lemma TitsRep.busemann [∀ i, CAT0 (X i)] (h : L.TitsRep ξ η)
    (hx : L.Rep x p) (hy : L.Rep y q) :
    Tendsto (fun i ↦ (s i : ℝ)^2 * (ξ i).busemann (x i) (y i)) u
      (𝓝 (η.busemann p q)) := by
  have hQ (t : ℝ) : Tendsto (fun i ↦ (s i : ℝ)^2 * (ξ i).Q (x i) (y i) t) u
      (𝓝 (η.Q p q t)) := by
    refine ((((hy.dist (h hx t)).pow _).sub ((h.speed.pow _).const_mul _)).div_const _).congr
      fun i ↦ ?_
    unfold Tits.Q
    ring
  rw [tendsto_order]
  constructor
  · intro b hb
    have he : Tendsto (fun t : ℝ ↦ dist p q ^ 2 / 2 / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have he' := (η.tendsto_Q p q).sub he
    rw [sub_zero] at he'
    obtain ⟨t, ht, ht'⟩ := ((eventually_gt_atTop 0).and (he'.eventually (lt_mem_nhds hb))).exists
    change b < η.Q p q t - dist p q ^ 2 / 2 / t at ht'
    rw [← div_mul_eq_div_div] at ht'
    filter_upwards [((hQ t).sub (((hx.dist hy).pow 2).div_const (2*t))).eventually
      (lt_mem_nhds ht')] with i hi
    have hg := mul_le_mul_of_nonneg_left ((ξ i).Q_le (x i) (y i) ht) (sq_nonneg (s i : ℝ))
    rw [mul_pow] at hi
    rw [mul_add, ← mul_div_assoc] at hg
    linarith
  · intro b hb
    obtain ⟨t, ht, ht'⟩ := ((eventually_gt_atTop 0).and
      ((η.tendsto_Q p q).eventually (gt_mem_nhds hb))).exists
    filter_upwards [(hQ t).eventually (gt_mem_nhds ht')] with i hi
    exact (mul_le_mul_of_nonneg_left ((ξ i).busemann_le_Q _ _ ht) (sq_nonneg _)).trans_lt hi

lemma TitsRep.pairing_ge (h : L.TitsRep ξ η) {ξ' : ∀ i, Tits (X i)} {η' : Tits Y}
    (h' : L.TitsRep ξ' η') {a : ℝ}
    (ha : Tendsto (fun i ↦ (s i : ℝ)^2 * pairing (ξ i) (ξ' i)) u (𝓝 a)) :
    a ≤ pairing η η' := by
  obtain ⟨d, hd⟩ := (h'.bound.symm.trans h.bound).exists_tendsto
  have hp := tendsto_nhds_unique ha (show Tendsto _ _ (𝓝
      ((dist η 0 ^ 2 + dist η' 0 ^ 2 - d ^ 2) / 2)) from
    ((((h.speed.pow 2).add (h'.speed.pow 2)).sub (hd.pow 2)).div_const 2).congr
      fun i ↦ by unfold pairing; ring)
  rw [hp, pairing]
  linarith [pow_le_pow_left₀ dist_nonneg (h.dist_le h' hd) 2]

end XUL

namespace UltraLimit

def TitsRep (ξ : ∀ i, Tits (X i)) (η : Tits (UltraLimit u s o)) : Prop :=
  ∀ ⦃x : ∀ i, X i⦄ ⦃p : UltraLimit u s o⦄, Represents x p →
    ∀ t, Represents (fun i ↦ (ξ i).ray (x i) t) (η.ray p t)

def titsLim (u : Ultrafilter ι) (s : ι → ℝ≥0) (o : ∀ i, X i)
    (ξ : ∀ i, Tits (X i)) : Tits (UltraLimit u s o) :=
  Classical.epsilon (TitsRep ξ)

variable {p q : UltraLimit u s o} {ξ : ∀ i, Tits (X i)} {η : Tits (UltraLimit u s o)}

end UltraLimit
end OAI.NumberTheory.Langlands
