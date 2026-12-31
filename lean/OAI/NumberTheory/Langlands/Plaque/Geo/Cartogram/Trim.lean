module

public import OAI.NumberTheory.Langlands.Plaque.Geo.Cartogram
import OAI.NumberTheory.Langlands.Plaque.Geo.GeoTransversal
import Mathlib.Topology.Metrizable.Urysohn
import OAI.NumberTheory.Langlands.Jordan.Subdivision

/-!
# Transport and trim framed plaques
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Plaque.Geo.Cartogram

open Topology.Langlands

open Set

open _root_.MeasureTheory Filter _root_.Topology

variable {J D H : Type} [MeasurableSpace J] [MeasurableSpace D] [MeasurableSpace H]
  [Group J] [TopologicalSpace H] [MulAction Jᵐᵒᵖ D]
  {G : Geo J D H} {K : Subgroup J}
  [Group H] [TopologicalSpace J] [TopologicalSpace D]
  (ok : G.OK)

variable [IsTopologicalGroup J] [T2Space J] [LocallyCompactSpace J]
  [SecondCountableTopology J] [BorelSpace J]
  [T2Space D] [LocallyCompactSpace D] [SecondCountableTopology D] [BorelSpace D]
  [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
  [SecondCountableTopology H] [BorelSpace H]

set_option linter.unusedSectionVars false


include ok

private lemma shift_masks (s : G.Cartogram K) (g : H) (m : Fin s.n → Jordan G.ν)
    (sub : ∀ i, MapsTo (· * g) (m i : Set H) (s.foot i).mask) :
    let f : Fin s.n → G.Foot := fun i => ⟨(s.foot i).base,m i⟩
    ∃ r a, (⟨s.n,f,r,a⟩ : G.Cartogram K).Slides s g := by
  intro f
  let k : G.Frame := (g,1,1)
  have move (i) (z : G.Frame) :
      G.view (G.view (f i).base z) k = G.view (s.foot i).base (z*k) := ok.act ..
  have level (z : G.Frame) (hz : z.2.1 ∈ K) : (z*k).2.1 ∈ K := K.mul_mem hz K.one_mem
  have reads i : (f i).Reads K := by
    intro z hz w hw e
    refine mul_right_cancel (b := k) (s.reads i
      ⟨(sub i).closure (continuous_id.mul continuous_const) hz.1,level z hz.2.1,trivial⟩
      ⟨(sub i).closure (continuous_id.mul continuous_const) hw.1,level w hw.2.1,trivial⟩ ?_)
    rw [← move,← move,e]
  have map (i) : MapsTo (G.view · k) ((f i).tube K) ((s.foot i).tube K) := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨z*k,⟨sub i hz.1,level z hz.2.1,trivial⟩, (move _ _).symm⟩
  refine ⟨reads, fun i j ne => disjoint_left.mpr
    (fun _ hd hd' => disjoint_left.mp (s.apart ne) (map _ hd) (map _ hd')), ?_⟩
  intro x hx
  obtain ⟨i,u,hu,rfl⟩ := (mem_front _).mp hx
  exact s.mem_front.mpr ⟨i,u*g,sub i hu,(ok.shift_shift _ _ _).symm⟩

lemma exists_translate (s : G.Cartogram K) (g : H) :
    ∃ t : G.Cartogram K, t.Slides s g ∧ s.Slides t g⁻¹ := by
  let := ok.isMulRightInvariant
  let e := Homeomorph.mulRight g
  let m (i) : Jordan G.ν :=
    ⟨e ⁻¹' (s.foot i).mask, ⟨⟨(s.foot i).mask.measurableSet.preimage e.continuous.measurable,
      by rw [← e.preimage_frontier]
         exact (measure_preimage_mul_right G.ν g _).trans (s.foot i).mask.isJordan.null⟩,
      by rw [← e.preimage_closure]
         exact e.isCompact_preimage.mpr (s.foot i).mask.isJordan.compact⟩⟩
  obtain ⟨r,a,h⟩ := shift_masks ok s g m (fun _ _ h => h)
  refine ⟨_,h,?_⟩
  intro x hx
  obtain ⟨i,u,hu,rfl⟩ := s.mem_front.mp hx
  have hv : u*g⁻¹ ∈ m i := by
    change u*g⁻¹*g ∈ (s.foot i).mask
    rwa [inv_mul_cancel_right]
  exact (mem_front _).mpr ⟨i,u*g⁻¹,hv,(ok.shift_shift _ _ _).symm⟩

lemma Slides.le (hK : IsCO K) {s t : G.Cartogram K} {g} (h : s.Slides t g) :
    G.μ.real s.land ≤ G.μ.real t.land := by
  let := ok.prob
  have i : s.land ⊆ (G.view · (g,1,1)) ⁻¹' t.land := by
    intro _ hd; rw [mem_preimage,ok.as_shift]; exact h.land ok hd
  unfold Measure.real
  rw [← (ok.invariant (g,1,1)).measure_preimage
    (t.small_land ok hK).measurableSet.nullMeasurableSet]
  exact measureReal_mono i

lemma Slides.mul {s t u : G.Cartogram K} {g h} (a : s.Slides t g) (b : t.Slides u h) :
    s.Slides u (g*h) := by
  intro x hx
  dsimp only
  rw [← ok.shift_shift]
  exact b (a hx)

private lemma trim_mask (m : Jordan G.ν) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : Jordan G.ν, G.ν.real m ≤ G.ν.real t + δ ∧
      ∀ᶠ g : H in 𝓝 1, MapsTo (· * g) (t : Set H) m := by
  let := ok.isHaarMeasure
  have e := measure_interior_of_null_frontier m.isJordan.null
  obtain ⟨C,i,c,h⟩ := isOpen_interior.measurableSet.exists_isCompact_lt_add
    (e.trans_ne m.finite) (ENNReal.ofReal_pos.mpr hδ).ne'
  obtain ⟨t,-,j,k⟩ := Jordan.exists_between G.ν c isOpen_interior i
  refine ⟨t,?_,?_⟩
  · unfold Measure.real
    rw [e] at h
    have v := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨t.finite,ENNReal.ofReal_ne_top⟩)
      (h.le.trans (add_le_add_left (measure_mono j) _))
    rwa [ENNReal.toReal_add t.finite ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hδ.le] at v
  · obtain ⟨U,V,-,op,inc,one,mul⟩ := generalized_tube_lemma t.isJordan.compact
      (isCompact_singleton (x := (1:H))) (isOpen_interior.preimage continuous_mul)
      (by rintro ⟨x,y⟩ ⟨hx,hy⟩; change y = 1 at hy; subst y; simpa using k hx)
    filter_upwards [op.mem_nhds (one rfl)] with g hg x hx
    exact interior_subset (mul (a:=(x,g)) ⟨inc (subset_closure hx),hg⟩)

variable [Nonempty D]

lemma sum_area (s : G.Cartogram K) (hK : IsCO K) :
    ∑ i, (s.foot i).area = G.μ.real s.land / G.vol.real K :=
  ok.union_area hK s.foot s.reads s.apart

/-- One collar slides into the original map throughout a neighborhood. -/
theorem trim (s : G.Cartogram K) (hK : IsCO K) {ε : ℝ} (he : 0 < ε) :
    ∃ t : G.Cartogram K, G.μ.real s.land < G.μ.real t.land + ε ∧
      ∀ᶠ g in 𝓝 (1:H), t.Slides s g := by
  have vp := ok.vol_pos hK
  let δ := ε / G.vol.real K / (s.n+1)
  have hδ : 0 < δ := by unfold δ; positivity
  choose m area map using (fun i => trim_mask ok (s.foot i).mask hδ)
  obtain ⟨r,a,_⟩ := shift_masks ok s 1 m (fun i => (map i).self_of_nhds)
  let t : G.Cartogram K := ⟨_,_,r,a⟩
  refine ⟨t,?_,?_⟩
  · apply (div_lt_div_iff_of_pos_right vp).mp
    rw [add_div, ← s.sum_area ok hK, ← t.sum_area ok hK]
    refine lt_of_le_of_lt
      (b := ∑ i : Fin t.n, ((t.foot i).area + δ))
      (Finset.sum_le_sum (fun i _ => area i)) ?_
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have : ((t.n:ℝ)+1)*δ = ε / G.vol.real K := by
      dsimp [δ,t]
      field_simp
    linarith
  · filter_upwards [eventually_all.mpr map] with g h
    obtain ⟨_,_,v⟩ := shift_masks ok s g m h
    exact v

/-- Fine subdivisions admit a common translated collar on each cell. -/
theorem eventually_part (s : G.Cartogram K) (hK : IsCO K)
    (Ω : Jordan G.ν) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ p : Finpartition Ω in atBot, ∀ m ∈ p.parts,
      ∃ t : G.Cartogram K, G.μ.real s.land < G.μ.real t.land + ε ∧
        ∀ g ∈ closure (m : Set H), t.Slides s g := by
  let := ok.isHaarMeasure
  obtain ⟨b,i,v⟩ := s.trim ok hK he
  have n (x : H) : {g | b.Slides s (x⁻¹*g)} ∈ 𝓝 x := by
    have h : Tendsto (fun g => x⁻¹*g) (𝓝 x) (𝓝 1) := by
      have c : Continuous (fun g => x⁻¹*g) := by fun_prop
      simpa using c.tendsto x
    exact h.eventually v
  filter_upwards [Ω.eventually_small _ (fun x _ => n x)] with p hp m hm
  obtain ⟨x,-,h⟩ := hp m hm
  obtain ⟨t,h₁,h₂⟩ := b.exists_translate ok x
  exact ⟨t, lt_of_lt_of_le i (add_le_add_left (h₂.le ok hK) _), fun g hg => by
    simpa using h₁.mul ok (h hg)⟩

theorem cut (s : G.Cartogram K) (hK : IsCO K)
    {u : Set D} (hu : G.Large u) (fix : Plaques.Fixed K u) :
    ∃ t : G.Cartogram K, t.Sub s ∧ t.land = s.land ∩ u := by
  choose m sub trace tube using (fun i => ok.cut_tube hK hu fix (s.foot i))
  obtain ⟨r,a,h⟩ := shift_masks ok s 1 m
    (fun i x hx => show x * 1 ∈ _ from (mul_one x).symm ▸ sub i hx)
  let t : G.Cartogram K := ⟨_,_,r,a⟩
  refine ⟨t, fun x hx => ?_,?_⟩
  · have v : G.shift x 1 ∈ s.front := h hx
    rwa [ok.shift_one] at v
  rw [land,land,iUnion_inter]
  exact iUnion_congr tube

end OAI.NumberTheory.Langlands.Plaque.Geo.Cartogram
