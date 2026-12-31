module

public import OAI.NumberTheory.Langlands.Price.SeqDefs
public import OAI.NumberTheory.Langlands.Price.RCost
public import OAI.NumberTheory.Langlands.DG.SeqTri

/-!
# Bounds on the eventual ranks (profiles)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Price

open CategoryTheory Filter Topology DG

variable {D : DGCat.{0}} [Stable D] {P : Price D.triCat}
variable {X Y Z : Diag seq D} {p u v : ℝ}

lemma Cap.mono (h : P.Cap X p u) (e : u ≤ v) : P.Cap X p v := fun _ lt => h _ (e.trans_lt lt)

lemma Cap.nonneg (h : P.Cap X p u) : 0 ≤ u := by
  by_contra! a
  obtain ⟨_,_,k⟩ := h 0 a 0
  exact not_lt.mpr (P.rk_nonneg ..) k

lemma Cap.eventually (h : P.Cap X p u) (hv : u < v) (i : ℕ) :
    ∀ᶠ j in atTop, ∃ e : i ≤ j, P.rk p (X.go e) < v := by
  obtain ⟨m,e,k⟩ := h v hv i
  filter_upwards [eventually_ge_atTop m] with j ej
  refine ⟨e.trans ej, ?_⟩
  rw [← X.go_go e ej]
  exact (P.rk_comp_le_left ..).trans_lt k

lemma Cap.iso (h : P.Cap X p u) (e : X ≅ Y) : P.Cap Y p u := by
  intro w hw i
  obtain ⟨j,le,k⟩ := h w hw i
  exact ⟨j,le,(P.rk_square p (seq.go_naturality e.hom le)).trans_lt k⟩

lemma Cap.ext (hx : P.Cap X p u) (hz : P.Cap Z p v)
    (t : (seq ⤇ D).triCat.ext X Y Z) : P.Cap Y p (u+v) := by
  obtain ⟨f,g,t⟩ := t
  intro w hw i
  obtain ⟨u', hu, k⟩ := exists_between (show u < w-v by linarith)
  obtain ⟨j,ij,b⟩ := hz (w-u') (by linarith) i
  obtain ⟨m,jm,a⟩ := hx u' hu j
  refine ⟨m,ij.trans jm,?_⟩
  rw [← Y.go_go ij jm]
  refine (P.rk_five p (t.vertex j) _ _).trans_lt ?_
  rw [← seq.go_naturality, seq.go_naturality g]
  exact (add_lt_add ((P.rk_comp_le_left ..).trans_lt a)
    ((P.rk_comp_le_right ..).trans_lt b)).trans_eq (by ring)

/-- Bound the profile by arbitrarily late object ranks. -/
lemma cap_of_frequently (h : ∀ w, u < w → ∃ᶠ i : ℕ in atTop, P.r p (X.ob i) < w) :
    P.Cap X p u := by
  intro w hw i
  obtain ⟨j,a,b⟩ := ((h w hw).and_eventually (eventually_ge_atTop i)).exists
  exact ⟨j,b,(P.rk_le_target ..).trans_lt a⟩

lemma cap_of_tendsto (h : Tendsto (fun i : ℕ => P.r p (X.ob i)) atTop (𝓝 u)) :
    P.Cap X p u :=
  cap_of_frequently fun _ hw => (h.eventually (gt_mem_nhds hw)).frequently

lemma cap_zero (h : ∀ i, P.r p (X.ob i) = 0) : P.Cap X p 0 :=
  cap_of_tendsto (tendsto_const_nhds.congr (fun i => (h i).symm))

lemma cap_const (hc : seq.IsConst X) (i : ℕ) : P.Cap X p v ↔ P.r p (X.ob i) ≤ v := by
  constructor
  · intro h
    by_contra! lt
    obtain ⟨j,e,k⟩ := h _ lt i
    have := hc.go e
    exact (P.rk_iso ..).not_lt k
  · intro h w hw j
    have := hc.go (le_max_left i j)
    exact ⟨max i j, le_max_right .., (P.rk_le_target ..).trans_lt
      ((P.r_iso p (asIso (X.go (le_max_left i j)))).symm.trans_lt (h.trans_lt hw))⟩

/-- If the middle maps are injective at floor p, bound subobject profile. -/
lemma Cap.sub {f : X ⟶ Y} (hy : P.Cap Y p u)
    (h : ∀ i, P.rk p (atV f i) = P.r p (X.ob i)) : P.Cap X p u := by
  intro w hw i
  obtain ⟨j,e,k⟩ := hy w hw i
  refine ⟨j,e,?_⟩
  rw [← P.rk_comp_mono (h j), seq.go_naturality]
  exact (P.rk_comp_le_right ..).trans_lt k

lemma Cap.quot {f : X ⟶ Y} (hx : P.Cap X p u)
    (h : ∀ i, P.rk p (atV f i) = P.r p (Y.ob i)) : P.Cap Y p u := by
  intro w hw i
  obtain ⟨j,e,k⟩ := hx w hw i
  refine ⟨j,e,?_⟩
  rw [← P.rk_comp_epi (h i), ← seq.go_naturality]
  exact (P.rk_comp_le_left ..).trans_lt k

lemma Cap.cut (hy : P.Cap Y p u) (t : (seq ⤇ D).triCat.ext X Y Z)
    (cuts : ∀ i, ∃ q, P.High q (X.ob i) ∧ P.Low q (Z.ob i)) :
    P.Cap X p u ∧ P.Cap Z p u := by
  obtain ⟨f,g,t⟩ := t
  have h (i) : P.rk p (atV f i) = P.r p (X.ob i) ∧ P.rk p (atV g i) = P.r p (Z.ob i) := by
    obtain ⟨q,x,z⟩ := cuts i
    have c : P.IsCut q (X.ob i) (Y.ob i) (Z.ob i) := ⟨x,z,(t.vertex i).ext⟩
    have e := P.rk_add p (t.vertex i)
    rw [P.r_split p c] at e
    constructor <;> linarith only [e, P.rk_le_source p (atV f i), P.rk_le_target p (atV g i)]
  exact ⟨hy.sub fun i => (h i).1, hy.quot fun i => (h i).2⟩

lemma RankNull.nullProfile (h : P.RankNull (atTop : Filter ℕ) X.ob) :
    P.NullProfile X := fun p => cap_of_tendsto (h p)

lemma nullProfile_of_proZero (P : Price D.triCat) (h : seq.ProZero X) : P.NullProfile X := by
  intro p w hw i
  obtain ⟨j,e,k⟩ := h i
  exact ⟨j,e,by rw [k,P.rk_zero]; exact hw⟩

lemma NullProfile.finite (h : P.NullProfile X) : P.FiniteProfile X :=
  ⟨fun p => ⟨_,h p⟩, 0,0,fun p _ => h p⟩

lemma NullProfile.iso (h : P.NullProfile X) (e : X ≅ Y) : P.NullProfile Y :=
  fun p => (h p).iso e

lemma FiniteProfile.dom (h : P.FiniteProfile X)
    (d : ∀ ⦃p v⦄, P.Cap X p v → P.Cap Y p v) : P.FiniteProfile Y := by
  obtain ⟨a,b,k⟩ := h.compact
  exact ⟨fun p => ⟨_,d (h.finite p).choose_spec⟩, a,b,fun p hp => d (k p hp)⟩

lemma FiniteProfile.iso (h : P.FiniteProfile X) (e : X ≅ Y) : P.FiniteProfile Y :=
  h.dom fun _ _ k => k.iso e

lemma NullProfile.ext (hx : P.NullProfile X) (hz : P.NullProfile Z)
    (t : (seq ⤇ D).triCat.ext X Y Z) : P.NullProfile Y :=
  fun p => ((hx p).ext (hz p) t).mono (zero_add 0).le

lemma FiniteProfile.ext (hx : P.FiniteProfile X) (hz : P.FiniteProfile Z)
    (t : (seq ⤇ D).triCat.ext X Y Z) : P.FiniteProfile Y := by
  obtain ⟨a,b,k⟩ := hx.compact
  obtain ⟨a',b',k'⟩ := hz.compact
  refine ⟨fun p => ⟨_,(hx.finite p).choose_spec.ext (hz.finite p).choose_spec t⟩,
    min a a', max b b', fun p hp => ((k p ?_).ext (k' p ?_) t).mono (zero_add 0).le⟩
  · exact fun h => hp (Set.Icc_subset_Icc (min_le_left ..) (le_max_left ..) h)
  · exact fun h => hp (Set.Icc_subset_Icc (min_le_right ..) (le_max_right ..) h)

lemma finiteProfile_const (P : Price D.triCat) (h : seq.IsConst X) : P.FiniteProfile X := by
  obtain ⟨a,b,lo,hi⟩ := P.bounded (X.ob 0)
  refine ⟨fun p => ⟨_,(cap_const h 0).mpr le_rfl⟩, a-1,b,fun p hp => (cap_const h 0).mpr ?_⟩
  rcases not_and_or.mp hp with l|r
  · exact (P.r_ge (P.high_ge (P.high_mono lo (by linarith)))).le
  · exact (P.r_low (P.low_mono hi (le_of_not_ge r))).le

lemma NullProfile.zero (hx : P.NullProfile X) (h : seq.IsConst X) : Limits.IsZero X := by
  have z : Limits.IsZero (X.ob 0) :=
    P.isZero_iff_r.mpr fun p => ((cap_const h 0).mp (hx p)).antisymm (P.r_nonneg ..)
  exact (Limits.IsZero.iff_id_eq_zero _).mpr ((h.bijective_zero X).1 (z.eq_of_src ..))

end OAI.NumberTheory.Langlands.Price
