module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Box

/-! # Discrete convex polygons

A discrete maximum principle and slope calculus for the lower
polygon. `IsLowerPolygon.maximal` verifies that the polygon predicate
indeed means lower convex envelope.
Positive-part sum as support function. Some consequences
for box spans.

Also bounds for sums over index sets.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Finset

variable {γ β : ℕ → ℝ} {n k : ℕ} {s : ℝ}

/-! ## Ordinates -/

@[simp] lemma ordinate_zero (γ : ℕ → ℝ) : ordinate γ 0 = 0 := by simp [ordinate]

lemma ordinate_succ (γ : ℕ → ℝ) (i : ℕ) :
    ordinate γ (i+1) = ordinate γ i + γ i :=
  sum_range_succ _ _

lemma ordinate_eq_fin (γ : ℕ → ℝ) (k : ℕ) :
    ordinate γ k = ∑ i : Fin k, γ i :=
  (Fin.sum_univ_eq_sum_range γ k).symm

lemma ordinate_injective {n : ℕ}
    (h : ∀ k ≤ n, ordinate γ k = ordinate β k) {i : ℕ} (hi : i < n) : γ i = β i := by
  have hx := h (i+1) hi
  rwa [ordinate_succ, ordinate_succ, h i hi.le, add_right_inj] at hx


/-- The maximum vertical difference with a convex comparison
function occurs at a vertex. -/
lemma exists_vertex_max (γ : ℕ → ℝ) {f : ℕ → ℝ}
    (hf : MonotoneOn (fun i => f (i+1) - f i) (Set.Iio n)) :
    ∃ k, IsVertex n γ k ∧ ∀ i ≤ n, f i - ordinate γ i ≤ f k - ordinate γ k := by
  let g i := f i - ordinate γ i
  obtain ⟨j,hj,hmax⟩ := (range (n+1)).exists_max_image g ⟨0,by simp⟩
  let S := (range (n+1)).filter fun i => g i = g j
  have hS : S.Nonempty := ⟨j,mem_filter.mpr ⟨hj,rfl⟩⟩
  let k := S.min' hS
  have hk : k ∈ S := min'_mem S hS
  obtain ⟨hkr,hg⟩ := mem_filter.mp hk
  have hle := mem_range.mp hkr
  have hmg (i) (hi : i ≤ n) : g i ≤ g k :=
    (hmax i (mem_range.mpr (by omega))).trans hg.ge
  refine ⟨k, ⟨by omega, ?_⟩, hmg⟩
  by_cases hz : k = 0
  · exact .inl hz
  right
  by_cases hn : k = n
  · exact .inl hn
  right
  have h0 : g (k-1) < g k := by
    refine lt_of_le_of_ne (hmg _ (by omega)) fun he => ?_
    have hm : k-1 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),he.trans hg⟩
    have : k ≤ k-1 := S.min'_le _ hm
    omega
  have h1 := hmg (k+1) (by omega)
  have h2 : f (k-1+1) - f (k-1) ≤ f (k+1) - f k :=
    hf (show k-1 < n by omega) (show k < n by omega) (by omega)
  unfold g at h0 h1
  have hh := ordinate_succ γ (k-1)
  rw [show k-1+1 = k by omega] at hh h2
  rw [ordinate_succ] at h1
  linarith only [h0,h1,h2,hh]

lemma ordinate_le (hb : MonotoneOn β (Set.Iio n))
    (h : ∀ k, IsVertex n γ k → ordinate β k ≤ ordinate γ k) {i} (hi : i ≤ n) :
    ordinate β i ≤ ordinate γ i := by
  obtain ⟨k,hk,hm⟩ := exists_vertex_max γ (n := n) (f := ordinate β) (by
    simpa [ordinate_succ] using hb)
  exact sub_nonpos.mp ((hm i hi).trans (sub_nonpos.mpr (h k hk)))

lemma IsLowerPolygon.maximal {K d : Type} [Field K] [Fintype d]
    {c : Submodule K (d → K) → ℝ} (h : IsLowerPolygon c γ)
    {f : ℕ → ℝ}
    (hf : MonotoneOn (fun i => f (i+1) - f i) (Set.Iio (Fintype.card d)))
    (hle : ∀ W : Submodule K (d → K), f (Module.finrank K W) ≤ c W) {k} (hk : k ≤ Fintype.card d) :
    f k ≤ ordinate γ k := by
  obtain ⟨j,hj,hm⟩ := exists_vertex_max γ hf
  obtain ⟨W,hW,e⟩ := h.attains hj
  exact sub_nonpos.mp ((hm k hk).trans (sub_nonpos.mpr (by rw [← e, ← hW]; exact hle W)))

/-! ## Slope thresholds -/

lemma numSlopesLE_le (n) (γ) (s) : numSlopesLE n γ s ≤ n := by
  unfold numSlopesLE
  exact (card_filter_le ..).trans (card_range _).le

lemma lt_numSlopesLE (h : MonotoneOn γ (Set.Iio n)) {i} :
    i < numSlopesLE n γ s ↔ i < n ∧ γ i ≤ s := by
  let S := (range n).filter (γ · ≤ s)
  constructor
  · intro hi
    have hi' := hi.trans_le (numSlopesLE_le ..)
    refine ⟨hi', le_of_not_gt (fun hgt => ?_)⟩
    have : S ⊆ range i := by
      intro j hj
      obtain ⟨hn,hj⟩ := mem_filter.mp hj
      exact mem_range.mpr (lt_of_not_ge fun hji =>
        hgt.not_ge ((h hi' (mem_range.mp hn) hji).trans hj))
    exact hi.not_ge ((card_le_card this).trans (card_range _).le)
  · rintro ⟨hi,hγ⟩
    have : range (i+1) ⊆ S := by
      intro j hj
      have hji : j ≤ i := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hn := hji.trans_lt hi
      exact mem_filter.mpr ⟨mem_range.mpr hn, (h hn hi hji).trans hγ⟩
    exact (card_range _).ge.trans (card_le_card this)

lemma numSlopesLE_eq_iff (h : MonotoneOn γ (Set.Iio n)) (hk : k ≤ n) :
    numSlopesLE n γ s = k ↔ (∀ i < n, γ i ≤ s ↔ i < k) := by
  constructor
  · rintro rfl i hi
    rw [lt_numSlopesLE h, and_iff_right hi]
  · intro hi
    have he : (range n).filter (γ · ≤ s) = range k := by
      ext i
      simp only [mem_filter, mem_range]
      by_cases h' : i < n
      · exact (and_iff_right h').trans (hi i h')
      · exact iff_of_false (fun h'' => h' h''.1) (fun h'' => h' (h''.trans_le hk))
    rw [numSlopesLE, he, card_range]

lemma numSlopesLE_vertex (h : MonotoneOn γ (Set.Iio n)) (s) :
    IsVertex n γ (numSlopesLE n γ s) := by
  have hk := numSlopesLE_le n γ s
  refine ⟨hk, ?_⟩
  by_cases hz : numSlopesLE n γ s = 0
  · exact .inl hz
  right
  rcases hk.eq_or_lt with he | hn
  · exact .inl he
  right
  exact lt_of_le_of_lt ((lt_numSlopesLE (s := s) h).mp (by omega)).2
    (lt_of_not_ge fun h' => lt_irrefl _ ((lt_numSlopesLE h).mpr ⟨hn,h'⟩))

lemma IsVertex.exists_cut (h : IsVertex n γ k) (hm : MonotoneOn γ (Set.Iio n)) :
    ∃ s, numSlopesLE n γ s = k := by
  obtain ⟨hk,hv⟩ := h
  by_cases hz : k = 0
  · subst k
    obtain ⟨s,hs⟩ := exists_lt (γ 0)
    exact ⟨s,(numSlopesLE_eq_iff hm hk).mpr fun i hi =>
      iff_of_false (hs.trans_le (hm ((Nat.zero_le i).trans_lt hi) hi (Nat.zero_le _))).not_ge
        (Nat.not_lt_zero _)⟩
  have hpos : k - 1 < n := by omega
  refine ⟨γ (k - 1),(numSlopesLE_eq_iff hm hk).mpr fun i hi => ?_⟩
  constructor
  · intro hi'
    by_contra! hk'
    have hkn := hk'.trans_lt hi
    exact ((hv.resolve_left hz).resolve_left hkn.ne).not_ge ((hm hkn hi hk').trans hi')
  · exact fun _ => hm hi hpos (by omega)

/-- Gap on the right of a threshold (including thresholds hitting slopes). -/
lemma gap_after (γ : ℕ → ℝ) (n : ℕ) (s : ℝ) :
    ∃ u, s < u ∧ ∀ i < n, s < γ i → u ≤ γ i := by
  let S := (range n).filter (fun i => s < γ i)
  by_cases h : S.Nonempty
  · obtain ⟨j,hj,hmin⟩ := S.exists_min_image γ h
    exact ⟨γ j,(mem_filter.mp hj).2, fun i hi hi' =>
      hmin i (mem_filter.mpr ⟨mem_range.mpr hi,hi'⟩)⟩
  · obtain ⟨u,hu⟩ := exists_gt s
    exact ⟨u,hu,fun i hi hi' => False.elim (h ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,hi'⟩⟩)⟩

/-! ## Support function -/

def posSum (γ : ℕ → ℝ) (n : ℕ) (s : ℝ) := ∑ i ∈ range n, max (s - γ i) 0

private lemma threshold_sum (γ : ℕ → ℝ) (s : ℝ) (hk : k ≤ n) :
    s * k - ordinate γ k =
      ∑ i ∈ range n, if i < k then s - γ i else 0 := by
  have : (range n).filter (· < k) = range k := by
    ext i; simp only [mem_filter, mem_range]; omega
  rw [← sum_filter, this, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_comm]
  rfl

private lemma threshold_le (γ : ℕ → ℝ) (s : ℝ) (i k : ℕ) :
    (if i < k then s - γ i else 0) ≤ max (s - γ i) 0 := by
  split
  · exact le_max_left ..
  · exact le_max_right ..

lemma le_posSum (γ : ℕ → ℝ) (s : ℝ) (hk : k ≤ n) :
    s * k - ordinate γ k ≤ posSum γ n s := by
  rw [threshold_sum _ _ hk]
  exact sum_le_sum fun i _ => threshold_le ..

lemma eq_posSum_iff (hk : k ≤ n) :
    s * k - ordinate γ k = posSum γ n s ↔
      ∀ i < n, if i < k then γ i ≤ s else s ≤ γ i := by
  rw [threshold_sum _ _ hk, posSum, sum_eq_sum_iff_of_le (fun i _ => threshold_le ..)]
  simp only [mem_range]
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  split <;> rw [eq_comm] <;> simp

lemma posSum_eq (h : MonotoneOn γ (Set.Iio n)) (s : ℝ) :
    posSum γ n s = s * numSlopesLE n γ s - ordinate γ (numSlopesLE n γ s) := by
  symm
  rw [eq_posSum_iff (numSlopesLE_le ..)]
  intro i hi
  split
  · exact ((lt_numSlopesLE h).mp ‹_›).2
  · exact le_of_not_ge fun hs => (by assumption : ¬ _) ((lt_numSlopesLE h).mpr ⟨hi,hs⟩)

section
open Module

variable {K d : Type} [Field K] [Fintype d] {c : Submodule K (d → K) → ℝ}
  {W U : Submodule K (d → K)}

lemma dim_le (W : Submodule K (d → K)) : finrank K W ≤ Fintype.card d :=
  W.finrank_le.trans (finrank_fintype_fun_eq_card K).le

omit [Fintype d] in
lemma IsLargest.unique (h : IsLargest c s W) (h' : IsLargest c s U) : W = U :=
  let e := le_antisymm (h'.le W) (h.le U)
  le_antisymm (h'.greatest e) (h.greatest e.symm)

lemma score_le_posSum (h : ordinate γ (finrank K W) ≤ c W) (s : ℝ) :
    score c s W ≤ posSum γ (Fintype.card d) s :=
  le_trans (sub_le_sub_left h _) (le_posSum _ _ (dim_le W))

lemma of_score_eq_posSum (h : ordinate γ (finrank K W) ≤ c W)
    (he : score c s W = posSum γ (Fintype.card d) s) :
    c W = ordinate γ (finrank K W) ∧
    (∀ i < finrank K W, γ i ≤ s) ∧
    (∀ i < Fintype.card d, finrank K W ≤ i → s ≤ γ i) := by
  have heq : c W = ordinate γ (finrank K W) := by
    unfold score at he
    linarith [le_posSum γ s (dim_le W)]
  rw [score, heq, eq_posSum_iff (dim_le W)] at he
  exact ⟨heq, fun i hi => by simpa [hi] using he i (hi.trans_le (dim_le W)),
    fun i hi hle => by simpa [hle.not_gt] using he i hi⟩

lemma IsLowerPolygon.score_max (h : IsLowerPolygon c γ) (s : ℝ) :
    IsGreatest (Set.range (score c s)) (posSum γ (Fintype.card d) s) := by
  constructor
  · obtain ⟨W,hW,hc⟩ := h.attains (numSlopesLE_vertex h.mono s)
    exact ⟨W, by rw [score, hW, hc, posSum_eq h.mono]⟩
  · rintro _ ⟨U,rfl⟩
    exact score_le_posSum (h.le U) s

/-- A unique maximizer means s is off all slopes. -/
lemma IsLowerPolygon.slope_ne_of_unique (h : IsLowerPolygon c γ)
    (hu : ∀ U, W ≠ U → score c s U < score c s W)
    (i : ℕ) (hi : i < Fintype.card d) : γ i ≠ s := by
  intro he
  -- right endpoint gives dim W > i. enforce left endpoint by perturbing s down.
  have hdim (r : ℝ) (hr : r ≤ s)
      (hg : ∀ j < Fintype.card d, γ j < s → γ j ≤ r) :
      finrank K W = numSlopesLE (Fintype.card d) γ r := by
    obtain ⟨U,hU,hc⟩ := h.attains (numSlopesLE_vertex h.mono r)
    have hscore : score c s U = posSum γ (Fintype.card d) s := by
      rw [score, hc, hU, eq_posSum_iff (numSlopesLE_le ..)]
      intro j hj
      split
      · exact ((lt_numSlopesLE h.mono).mp ‹_›).2.trans hr
      · rename_i hk
        exact le_of_not_gt fun hlt => hk ((lt_numSlopesLE h.mono).mpr ⟨hj,hg _ hj hlt⟩)
    have : W = U := by
      by_contra hne
      exact (hu U hne).not_ge ((score_le_posSum (h.le W) s).trans hscore.ge)
    rwa [this]
  have hlt : i < finrank K W := by
    rw [hdim s le_rfl (fun _ _ hl => hl.le)]
    exact (lt_numSlopesLE h.mono).mpr ⟨hi,he.le⟩
  obtain ⟨u, hs, hg⟩ := gap_after (fun i => -γ i) (Fintype.card d) (-s)
  have hr : -u < s := by linarith
  rw [hdim (-u) hr.le (fun j hj hl => by linarith [hg j hj (neg_lt_neg hl)]),
    lt_numSlopesLE h.mono, he] at hlt
  exact hr.not_ge hlt.2

end

open Filter

namespace BoxData.Conclusions

variable {S : Finset Nat.Primes} {d : Type} [Fintype d] {B : BoxData S d}
  {W : Submodule ℚ (d → ℚ)}

/-- Every maximizing space is within the span from slightly expanded
infinity bounds (even after a small tightening of all bounds). -/
lemma span_of_max (h : B.Conclusions) (hw : ∀ U, score B.cost s U ≤ score B.cost s W)
    {r : ℝ} (hr : s < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ H in atTop, W ≤ Submodule.span ℚ (cast '' B.box H r (-δ)) := by
  obtain ⟨_, _, hf, _⟩ := h.polygon
  obtain ⟨U,hU⟩ := hf s
  have hle := hU.greatest (le_antisymm (hU.le W) (hw U))
  obtain ⟨δ,hδ,he⟩ := hU.lower r (fun _ _ hi => hi.trans_lt hr)
  exact ⟨δ,hδ,he.mono fun _ hx => hle.trans hx⟩

/-- At a unique maximizer no expansion is necessary. -/
lemma span_of_unique (h : B.Conclusions) (hw : ∀ U, U ≠ W → score B.cost s U < score B.cost s W) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ H in atTop, W ≤ Submodule.span ℚ (cast '' B.box H s (-δ)) := by
  obtain ⟨γ,hp,hf,_⟩ := h.polygon
  obtain ⟨U,hU⟩ := hf s
  have : U = W := by_contra fun hne => (hw U hne).not_ge (hU.le W)
  subst U
  exact hU.lower s (fun i hi hle =>
    hle.lt_of_ne (hp.slope_ne_of_unique (fun U hne => hw U (Ne.symm hne)) i hi))

end BoxData.Conclusions

/-! ## Sums over index sets -/

variable {d : Type} [Fintype d]

/-- Initial segment of d w.r.t. numbering e. -/
def initialFinset (e : d ≃ Fin n) (k : ℕ) : Finset d :=
  univ.filter (fun i => (e i).val < k)

@[simp] lemma mem_initialFinset {e : d ≃ Fin n} {i : d} :
    i ∈ initialFinset e k ↔ (e i).val < k := by simp [initialFinset]

lemma sum_initialFinset (e : d ≃ Fin n) (γ : ℕ → ℝ) (hk : k ≤ n) :
    ∑ i ∈ initialFinset e k, γ (e i) = ordinate γ k := by
  unfold ordinate
  refine sum_bij (fun i _ => (e i).val)
    (fun _ hi => mem_range.mpr (mem_initialFinset.mp hi))
    (fun _ _ _ _ hij => e.injective (Fin.ext hij)) ?_ (fun _ _ => rfl)
  intro j hj
  have hj := mem_range.mp hj
  exact ⟨e.symm ⟨j,hj.trans_le hk⟩, by simpa, by simp⟩

lemma card_initialFinset (e : d ≃ Fin n) (hk : k ≤ n) :
    (initialFinset e k).card = k := by
  simpa [ordinate] using sum_initialFinset e (fun _ => 1) hk

lemma sum_gap_of_ne_initial (h : MonotoneOn γ (Set.Iio n)) (e : d ≃ Fin n)
    {I : Finset d} (hI : I.card = k) (hne : I ≠ initialFinset e k) :
    k < n ∧ ordinate γ k + (γ k - γ (k-1)) ≤ ∑ i ∈ I, γ (e i) := by
  classical
  let J := initialFinset e k
  have hk : k ≤ n := by simpa [hI, Fintype.card_congr e] using I.card_le_univ
  have he : I.card = J.card := hI.trans (card_initialFinset e hk).symm
  have hd : (I \ J).Nonempty := sdiff_nonempty.mpr fun hsub =>
    hne (eq_of_subset_of_card_le hsub he.ge)
  have hn : k < n := by
    obtain ⟨i,hi⟩ := hd
    exact lt_of_le_of_lt (not_lt.mp (mt mem_initialFinset.mpr (mem_sdiff.mp hi).2)) (e i).isLt
  have hp := Nat.sub_le k 1
  have hlo : ∑ _i ∈ I \ J, γ k ≤ ∑ i ∈ I \ J, γ (e i) :=
    sum_le_sum fun i hi => h hn (e i).isLt
      (not_lt.mp (mt mem_initialFinset.mpr (mem_sdiff.mp hi).2))
  have hhi : ∑ i ∈ J \ I, γ (e i) ≤ ∑ _i ∈ J \ I, γ (k-1) :=
    sum_le_sum fun i hi => h (e i).isLt (hp.trans_lt hn)
      (by have := mem_initialFinset.mp (mem_sdiff.mp hi).1; omega)
  refine ⟨hn, ?_⟩
  rw [← le_sub_iff_add_le', ← sum_initialFinset e γ hk, ← sum_sdiff_sub_sum_sdiff]
  refine le_trans ?_ (sub_le_sub hlo hhi)
  rw [sum_const, sum_const, ← card_sdiff_comm he, ← smul_sub, nsmul_eq_mul]
  have hc : 1 ≤ ((I \ J).card : ℝ) := by exact_mod_cast card_pos.mpr hd
  exact le_mul_of_one_le_left (sub_nonneg.mpr (h (hp.trans_lt hn) hn hp)) hc

lemma ordinate_le_sum (h : MonotoneOn γ (Set.Iio n)) (e : d ≃ Fin n)
    {I : Finset d} (hI : I.card = k) :
    ordinate γ k ≤ ∑ i ∈ I, γ (e i) := by
  by_cases he : I = initialFinset e k
  · have hk : k ≤ n := by simpa [hI, Fintype.card_congr e] using I.card_le_univ
    rw [he, sum_initialFinset _ _ hk]
  · obtain ⟨hk,hl⟩ := sum_gap_of_ne_initial h e hI he
    exact le_trans (le_add_of_nonneg_right
      (sub_nonneg.mpr (h ((Nat.sub_le k 1).trans_lt hk) hk (Nat.sub_le k 1)))) hl

end OAI.NumberTheory.Transcendence.CurvePeriods
