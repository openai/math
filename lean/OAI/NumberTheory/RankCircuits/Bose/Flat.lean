module

public import OAI.NumberTheory.RankCircuits.Bose.Motion
public import Mathlib.Topology.Algebra.IsUniformGroup.Basic
public import Mathlib.Analysis.SpecificLimits.Normed

/-! # Limiting prices on an asymptotic flat -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Bose

open scoped Classical
open OAI.NumberTheory.ExtendedRiemannHypothesis Chip Filter Topology

variable {S K : Type} {W : Finset S → ℝ}
  [Field K] {v : AbsoluteValue K ℝ} (P : Price W v)

variable {E : Type}

/-- Billed placement of a pair, including the temperature factor. -/
def billPair (site : E → S) (t : ℝ) (p : Pair E) : Pair S :=
  ⟨site p.site, p.score / t⟩

def thermal (site : E → S) (t : ℝ) (r : Pair E) (F : Finset (Pair E)) :=
  (model P (billPair site t r) (F.image (billPair site t))).toReal

def Good (r : Pair E) (F : Finset (Pair E)) : Prop :=
  ∀ p ∈ F, p.score < r.score ∨ p = r

lemma Good.image {r : Pair E} {F} (h : Good r F) (site : E → S) {t : ℝ} (ht : 0 < t) :
    Good (billPair site t r) (F.image (billPair site t)) := by
  intro q hq
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
  exact (h p hp).imp (fun hl => div_lt_div_of_pos_right hl ht) (congrArg _)

lemma Good.subset {r : Pair E} {F G} (h : Good r F) (hg : G ⊆ F) : Good r G :=
  fun _ hp => h _ (hg hp)

lemma Good.insert {r : Pair E} {F} (h : Good r F) : Good r (insert r F) :=
  fun _ hp => (Finset.mem_insert.mp hp).elim Or.inr (h _)

lemma coe_thermal {r : Pair E} {F} (h : Good r F) (site : E → S) {t : ℝ} (ht : 0 < t) :
    (thermal P site t r F : EReal) =
      model P (billPair site t r) (F.image (billPair site t)) :=
  model_real _ _ _ (h.image _ ht)

variable {ι : Type*}

lemma hinge_tendsto {u : Ultrafilter ι} {x y : ι → ℝ} {d c : ℝ}
    (hx : Tendsto x u (𝓝 d)) (hy : Tendsto y u (𝓝 c))
    (hx0 : ∀ᶠ i in u, 0 ≤ x i) (hc : 0 < c) :
    Tendsto (fun i => hingeCost (x i) (y i)) u (𝓝 (hingeCost d c)) := by
  have hd : 0 ≤ d := ge_of_tendsto hx hx0
  rcases hd.eq_or_lt with rfl | hd
  · have hz : hingeCost 0 c = 0 := by simp [hingeCost]
    rw [hz]

    rcases Ultrafilter.eventually_or.mp (hx0.mono (fun i hi => hi.eq_or_lt)) with h | h
    · apply tendsto_const_nhds.congr'
      filter_upwards [h] with i hi
      simp [hingeCost,← hi]
    have ha : Tendsto (fun i => -y i / x i) u atBot := by
      refine tendsto_atBot.2 (fun b => ?_)
      filter_upwards [h, hy.neg.eventually_lt (hx.const_mul b)
        (by simpa)] with i hi hb
      exact (div_lt_iff₀ hi).mpr hb |>.le
    have hlog := ((Real.tendsto_exp_atBot.comp ha).const_sub 1).log (by norm_num)
    simpa [Function.comp_def,hingeCost] using hx.mul hlog.neg
  exact hx.mul ((((hy.neg.div hx hd.ne').rexp.const_sub 1).log (sub_ne_zero.mpr
    (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hc) hd)).ne')).neg)

/-- Family tending to a full Euclidean flat. -/
structure Air (ι : Type*) (E K S : Type) [PseudoMetricSpace E] [Field K] where
  u : Ultrafilter ι
  site : ι → E → S
  av : ι → AbsoluteValue K ℝ
  width : ι → Finset S → ℝ
  price : ∀ i, Price (width i) (av i)
  metric (x y) : Tendsto (fun i => (price i).d (site i x) (site i y)) u (𝓝 (dist x y))

/-- Family at temperature tending to a fixed positive temperature. -/
structure Heat (ι : Type*) (E K S : Type) [PseudoMetricSpace E] [Field K]
    extends Air ι E K S where
  t : ι → ℝ
  T : ℝ
  pos : 0 < T
  tendsto : Tendsto t u (𝓝 T)

namespace Heat
section Metric
variable [PseudoMetricSpace E] (L : Heat ι E K S)

lemma tpos : ∀ᶠ i in L.u, 0 < L.t i := L.tendsto.eventually_const_lt L.pos

def pair (i : ι) (p : Pair E) := billPair (L.site i) (L.t i) p

lemma tendsto_score (p : Pair E) :
    Tendsto (fun i => (L.pair i p).score) L.u (𝓝 (p.score / L.T)) :=
  tendsto_const_nhds.div L.tendsto L.pos.ne'

def U (r : Pair E) (F : Finset (Pair E)) :=
  limUnder L.u fun i => thermal (L.price i) (L.site i) (L.t i) r F

private def fee (r p : Pair E) (i : ι) :=
  hingeCost ((L.price i).d (L.site i p.site) (L.site i r.site))
    ((L.pair i r).score - (L.pair i p).score)

private lemma tendsto_fee (r p : Pair E) (h : p.score < r.score ∨ p = r) :
    Tendsto (L.fee r p) L.u
      (𝓝 (hingeCost (dist p.site r.site) ((r.score-p.score)/L.T))) := by
  rcases h with h|rfl
  · rw [sub_div]
    exact hinge_tendsto (L.metric ..) ((L.tendsto_score _).sub (L.tendsto_score _))
      (.of_forall fun i => (L.price i).d_nonneg ..)
      (sub_pos.mpr (div_lt_div_of_pos_right h L.pos))
  · unfold fee
    simp [hingeCost]

lemma tendsto_thermal {r F} (h : Good r F) :
    Tendsto (fun i => thermal (L.price i) (L.site i) (L.t i) r F) L.u (𝓝 (L.U r F)) := by
  obtain ⟨b,hb⟩ := (tendsto_finsetSum F (fun p hp => L.tendsto_fee _ _ (h p hp))).isBoundedUnder_le
  apply tendsto_nhds_limUnder
  refine (isCompact_Icc (a:=0) (b:=b) |>.ultrafilter_le_nhds
    (L.u.map _) (le_principal_iff.mpr ?_)).imp (fun x hx => hx.2)
  change ∀ᶠ i in L.u, thermal (L.price i) (L.site i) (L.t i) r F ∈ Set.Icc 0 b
  filter_upwards [L.tpos, show ∀ᶠ i in L.u, ∑ p ∈ F, L.fee r p i ≤ b from hb] with i hi hbi
  constructor
  · exact EReal.toReal_nonneg (model_nonneg ..)
  refine le_trans ?_ hbi
  rw [← EReal.coe_le_coe_iff, coe_thermal _ h _ hi,ereal_coe_sum]

  have hm := model_attach_many (L.price i) (L.pair i r) ∅ F (L.pair i) (fun _ => L.pair i r)
    (by simp)
  rw [Finset.empty_union,model_empty,zero_add] at hm
  exact hm.trans (Finset.sum_le_sum fun p hp =>
    (model_wire _ (L.pair i r) (L.pair i p)
      ((h p hp).imp (fun hl => div_lt_div_of_pos_right hl hi) (congrArg _))).le)

lemma U_empty (r : Pair E) : L.U r ∅ = 0 :=
  tendsto_nhds_unique (L.tendsto_thermal (by simp [Good]))
    (by simp [thermal,model_empty])

lemma U_wire {r p : Pair E} (h : p.score < r.score ∨ p = r) :
    L.U r {p} = hingeCost (dist p.site r.site) ((r.score-p.score)/L.T) := by
  refine tendsto_nhds_unique (L.tendsto_thermal (by simpa [Good])) ((L.tendsto_fee _ _ h).congr' ?_)
  filter_upwards [L.tpos] with i hi
  unfold thermal
  rw [Finset.image_singleton, model_wire]
  · rw [EReal.toReal_coe]; rfl
  exact h.imp (fun hl => div_lt_div_of_pos_right hl hi) (congrArg _)

lemma U_mono {F G : Finset (Pair E)} {r} (h : Good r G) (hs : F ⊆ G) :
    L.U r F ≤ L.U r G := by
  refine le_of_tendsto_of_tendsto (L.tendsto_thermal (h.subset hs)) (L.tendsto_thermal h) ?_
  filter_upwards [L.tpos] with i hi
  rw [← EReal.coe_le_coe_iff,coe_thermal _ (h.subset hs) _ hi,coe_thermal _ h _ hi]
  exact model_mono _ _ (Finset.image_subset_image hs)

lemma U_insert (r : Pair E) (F : Finset (Pair E)) :
    L.U r (insert r F) = L.U r F := by
  simp [U,thermal,model_insert]

lemma U_increment (r q : Pair E) (F G H : Finset (Pair E))
    (h : insert q F ⊆ H)
    (hr : Good r (H∪G)) (hq : Good q (F∪G)) :
    L.U r (H∪G) + L.U q F ≤ L.U r H + L.U q (F∪G) := by
  have hf := hq.subset Finset.subset_union_left
  have hh := hr.subset Finset.subset_union_left
  refine le_of_tendsto_of_tendsto ((L.tendsto_thermal hr).add (L.tendsto_thermal hf))
    ((L.tendsto_thermal hh).add (L.tendsto_thermal hq)) ?_
  filter_upwards [L.tpos] with i hi
  rw [← EReal.coe_le_coe_iff,EReal.coe_add,EReal.coe_add,coe_thermal _ hr _ hi,
    coe_thermal _ hf _ hi,coe_thermal _ hh _ hi,coe_thermal _ hq _ hi,
    Finset.image_union,Finset.image_union]
  have hm := model_increment (L.price i) (L.pair i r) (L.pair i q)
    (F.image (L.pair i)) (G.image (L.pair i)) (H.image (L.pair i))
  rw [← Finset.image_insert, Finset.union_eq_left.mpr (Finset.image_subset_image h)] at hm
  exact hm

lemma U_attach {I : Type} (s : Finset I)
    (r : Pair E) (H : Finset (Pair E)) (p q : I → Pair E)
    (h : Good r (H ∪ s.image p)) (hq : ∀ i ∈ s, q i ∈ insert r H)
    (hp : ∀ i ∈ s, (p i).score < (q i).score ∨ p i = q i) :
    L.U r (H ∪ s.image p) ≤ L.U r H +
      ∑ i ∈ s, hingeCost (dist (p i).site (q i).site) (((q i).score-(p i).score)/L.T) := by
  have hh := h.subset Finset.subset_union_left
  refine le_of_tendsto_of_tendsto (L.tendsto_thermal h)
    ((L.tendsto_thermal hh).add (tendsto_finsetSum s fun i hi => L.tendsto_fee _ _ (hp i hi))) ?_
  filter_upwards [L.tpos] with i hi
  rw [← EReal.coe_le_coe_iff,EReal.coe_add,coe_thermal _ h _ hi,
    coe_thermal _ hh _ hi,ereal_coe_sum,Finset.image_union,Finset.image_image]
  have hv : ∀ j ∈ s, L.pair i (q j) ∈ insert (L.pair i r) (H.image (L.pair i)) := by
    rw [← Finset.image_insert]
    exact fun j hj => Finset.mem_image_of_mem _ (hq j hj)
  refine (model_attach_many _ _ _ _ _ _ hv).trans (add_le_add le_rfl ?_)
  exact Finset.sum_le_sum fun j hj =>
    (model_wire _ (L.pair i (q j)) (L.pair i (p j))
      ((hp j hj).imp (fun hl => div_lt_div_of_pos_right hl hi) (congrArg _))).le

end Metric
end Heat
