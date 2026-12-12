module

public import OAI.NumberTheory.Vojta.Geometry.Height.ModelHeight
public import OAI.NumberTheory.Vojta.Geometry.Height.Metric
import OAI.NumberTheory.Transcendence.Geo.An.Conj
import OAI.NumberTheory.Transcendence.Geo.An.Separated
import OAI.NumberTheory.Transcendence.Geo.An.Proper
import Mathlib.Topology.UrysohnsLemma
import OAI.NumberTheory.Vojta.Geometry.Scheme.Separated

/-! Continuous archimedean metrics: existence and estimates at centers. -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter Topology
open OAI.NumberTheory.Transcendence.Arith NumberField

public section

namespace OAI.NumberTheory.Vojta.Geometry

variable {X : Scheme.{0}} {K : Type} [Field K] [NumberField K] {L : X.Line}

namespace HermitianMetric

lemma compact (π : X ⟶ Sp K) [IsProper π] : CompactSpace (X.pt ℂ) := by
  have : Finite ((Sp K).pt ℂ) :=
    Finite.of_surjective Sp.pt (fun x => ⟨_, Sp.pt_toRingHom x⟩)
  exact ⟨π.isProperMap_pt.isCompact_preimage isCompact_univ⟩

private def Good (L : X.Line) (w : X.pt ℂ → ℝ) :=
  ∀ {y : X.pt ℂ} {s : X.Raw}, L.RegAt y.support s →
    ContinuousAt (fun z : X.pt ℂ => w z * ‖z.eval s‖) y

private lemma local_metric [CompactSpace (X.pt ℂ)] [T2Space (X.pt ℂ)]
    (L : X.Line) (x : X.pt ℂ) :
    ∃ w : X.pt ℂ → ℝ, Good L w ∧ (∀ y, 0 ≤ w y) ∧ ∀ᶠ y in 𝓝 x, 0 < w y := by
  obtain ⟨t, ht⟩ := (L⁻¹).exists_frame' x.support
  obtain ⟨U, hU, ht⟩ := ht.exists_regOn
  obtain ⟨b, hb, hx, hn⟩ := exists_tsupport_one_of_isOpen_isClosed
    (U.isOpen.preimage Scheme.pt.continuous_support) isClosed_closure.isCompact
    (show IsClosed {x} from isClosed_singleton) (Set.singleton_subset_iff.mpr hU)
  refine ⟨fun y => b y * ‖y.eval t‖, ?_, fun y => mul_nonneg (hn y).1 (norm_nonneg _), ?_⟩
  · intro y s hs
    by_cases hy : y ∈ tsupport b
    · have hr := (ht (hb hy)).mul hs
      rw [inv_mul_cancel] at hr
      simp only [mul_assoc, ← norm_mul, ← map_mul]
      exact b.continuous.continuousAt.mul (Scheme.pt.continuousAt_eval hr.scheme).norm
    · refine (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
      simp [hz]
  · have : 0 < b x := (show b x = 1 from hx rfl).symm ▸ zero_lt_one
    filter_upwards [b.continuous.continuousAt.eventually (lt_mem_nhds this)] with y hy
    exact mul_pos hy (norm_pos_iff.mpr (t.isUnit.map y.eval).ne_zero)

lemma exists_metric (π : X ⟶ Sp K) [IsProper π] (L : X.Line) :
    Nonempty (HermitianMetric L) := by
  have := compact π
  have := sep_of_sep π
  choose w hw hn hp using local_metric L
  obtain ⟨J, _, hJ⟩ := isCompact_univ.elim_nhds_subcover
    (fun x => {y | 0 < w x y}) (fun x _ => hp x)
  let v (y) := ∑ x ∈ J, w x y
  have pos (y) : 0 < v y :=
    Finset.sum_pos' (fun x _ => hn x y) (by simpa using hJ (Set.mem_univ y))
  have good : Good L v := by
    intro y s hs
    simp only [v, Finset.sum_mul]
    exact tendsto_finsetSum J (fun x _ => hw x hs)
  refine ⟨⟨fun y => v y + v y.conj, fun _ => add_pos (pos _) (pos _), fun y => ?_, ?_⟩⟩
  · change _ + v y.conj.conj = _
    rw [Scheme.pt.conj_conj]
    exact add_comm ..
  · intro y s hs _
    simp only [add_mul]
    refine (good hs).add ?_
    have hs' : L.RegAt y.conj.support s := by simpa
    simpa [Function.comp_def] using (good hs').comp Scheme.pt.continuous_conj.continuousAt

section

variable {F G : Type} [Field F] [Field G]

@[expose] def price (m : HermitianMetric L) (x : X.pt F) (w : InfinitePlace F) : ℝ :=
  -Real.log (m.scale (x.map w.embedding))

lemma price_mk (m : HermitianMetric L) (x : X.pt F) (e : F →+* ℂ) :
    m.price x (.mk e) = -Real.log (m.scale (x.map e)) := by
  unfold price
  rcases InfinitePlace.embedding_mk_eq e with h | h
  · rw [h]
  · rw [h, show ComplexEmbedding.conjugate e = (starRingEnd ℂ).comp e from rfl,
      ← Scheme.pt.map_map, m.conj]

lemma price_map (m : HermitianMetric L) (x : X.pt F) (f : F →+* G) (w : InfinitePlace G) :
    m.price (x.map f) w = m.price x (w.comap f) := by
  rw [← w.mk_embedding, InfinitePlace.comap_mk, price_mk, price_mk, Scheme.pt.map_map]

end

lemma frame (S : CenterSpec) (m : HermitianMetric L)
    (π : X ⟶ Sp K) [IsProper π]
    {ι : Type} {u : Ultrafilter ι} {F : ι → Type}
    [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    (x : ∀ i, X.pt (F i)) (w : ∀ i, InfinitePlace (F i))
    {c : X} (hc : IsCenter u x (fun i => .inf (w i)) c)
    {s : X.Raw} (hs : L.RegAt c s) (hn : IsUnit (s c)) :
    AdNear u (fun i => .inf (w i)) (fun i => m.price (x i) (w i))
      (fun i => Real.log ((Place.inf (w i)).abv ((x i).eval s))) := by
  have := compact π
  have := sep_of_sep π
  let y (i) := (x i).map (w i).embedding
  have eq (i) (t : X.Raw) :
      ‖(y i).eval t‖ = (Place.inf (w i)).abv ((x i).eval t) := by
    unfold y; rw [Scheme.pt.eval_map, InfinitePlace.norm_embedding_eq]
    rfl
  let z := (u.map y).lim
  have hz : Tendsto y u (𝓝 z) := (u.map y).le_nhds_lim
  have sp : c ⤳ z.support := by
    refine S.specializes hc ?_ ?_
    · simpa only [Function.comp_def, y, Scheme.pt.support_map] using
        (Scheme.pt.continuous_support.tendsto z).comp hz
    · intro t ht
      obtain ⟨B, hB⟩ :=
        ((Scheme.pt.continuousAt_eval ht).tendsto.comp hz).norm.isBoundedUnder_le
      refine ⟨Finsupp.single none (Real.log B), ?_⟩
      change ∀ᶠ i in u, ‖(y i).eval t‖ ≤ B at hB
      filter_upwards [hB] with i hi
      rw [← eq, Place.base_inf, Finsupp.single_eq_same]
      exact hi.trans (Real.le_exp_log B)
  obtain ⟨t, ht⟩ := L.exists_frame' z.support
  have ht' : L.RegAt c (t : X.Raw) := (ht.eventually.filter_mono sp).self_of_nhds
  refine AdNear.trans ?_ (hc.change_frame ht' (Pi.isUnit_iff.mp t.isUnit c) hs hn)
  have ne (a : X.pt ℂ) : ‖a.eval t‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (t.isUnit.map a.eval).ne_zero
  have cont := m.continuous ht (Pi.isUnit_iff.mp t.isUnit z.support)
  obtain ⟨B, hB⟩ :=
    ((cont.log (mul_ne_zero (m.pos z).ne' (ne z))).tendsto.comp hz).abs.isBoundedUnder_le
  change ∀ᶠ i in u, |Real.log (m.scale (y i) * ‖(y i).eval t‖)| ≤ B at hB
  refine ⟨Finsupp.single none B, ?_⟩
  filter_upwards [hB] with i hi
  rw [price, ← eq, sub_eq_add_neg, ← neg_add, abs_neg,
    ← Real.log_mul (m.pos _).ne' (ne _), Place.base_inf, Finsupp.single_eq_same]
  exact hi

end HermitianMetric

end OAI.NumberTheory.Vojta.Geometry
