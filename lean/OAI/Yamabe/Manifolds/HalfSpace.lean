module
import Mathlib.Analysis.Calculus.ContDiff.Operations
public import OAI.Yamabe.Manifolds.Submanifolds
public import OAI.Yamabe.Manifolds.HalfSpaceChart
public import OAI.Yamabe.Manifolds.AtlasLocalDifferential
import Mathlib.Analysis.Calculus.TangentCone.Real

namespace OAI

/-!
# HasBoundaryCharts-space charts

Includes intervals as instances of `RegularModel` and `HasBoundaryCharts`.
-/

@[expose] public section

open Set Filter Topology
namespace Yamabe.Manifolds

variable {X E : Type*} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Y F : Type*} [TopologicalSpace Y] [Space Y] [Model Y F]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {x : X} {y : Y} {s : Set X} {t : Set Y} {m n : ℕ∞}

/-- HasBoundaryCharts-space chart at a point of a subset. -/
def BoundaryChartWithin (n : ℕ∞) (s : Set X) (x : X) : Prop :=
  ∃ (f : X → TangentFiber X) (g : E → X) (L : E →L[ℝ] ℝ), LocalInverseWithin n f g s {z | 0 ≤ L z} x

lemma halfWithin_univ : BoundaryChartWithin n univ x ↔ BoundaryChartAt n x := .rfl

lemma BoundaryChartWithin.mem (h : BoundaryChartWithin n s x) : x ∈ s := by
  obtain ⟨_,_,_,h⟩ := h; exact h.mem

lemma BoundaryChartWithin.of_le (h : BoundaryChartWithin n s x) (hm : m ≤ n) :
    BoundaryChartWithin m s x := by
  obtain ⟨_,_,_,h⟩ := h; exact ⟨_,_,_,h.of_le hm⟩

lemma BoundaryChartAt.of_le (h : BoundaryChartAt n x) (hm : m ≤ n) : BoundaryChartAt m x :=
  BoundaryChartWithin.of_le h hm

lemma HasBoundaryCharts.mono (h : HasBoundaryCharts X n) (hm : m ≤ n) : HasBoundaryCharts X m :=
  half_iff.mpr fun x => (h.halfAt n x).of_le hm

instance (priority := 4) [h : HasBoundaryCharts X ⊤] : HasBoundaryCharts X n := h.mono le_top
instance (priority := 3) [h : HasBoundaryCharts X 1] : HasBoundaryCharts X 0 := h.mono zero_le
instance (priority := 3) [h : HasBoundaryCharts X 2] : HasBoundaryCharts X 1 := h.mono (by decide)
instance (priority := 3) [h : HasBoundaryCharts X 3] : HasBoundaryCharts X 2 := h.mono (by decide)

lemma BoundaryChartWithin.eventually (h : BoundaryChartWithin n s x) :
    ∀ᶠ y in 𝓝[s] x, BoundaryChartWithin n s y := by
  obtain ⟨_,_,_,h⟩ := h
  exact h.eventually.mono fun _ hy => ⟨_,_,_,hy⟩

lemma BoundaryChartAt.eventually (h : BoundaryChartAt n x) : ∀ᶠ y in 𝓝 x, BoundaryChartAt n y := by
  rw [← nhdsWithin_univ]
  exact BoundaryChartWithin.eventually h

lemma BoundaryChartWithin.congr (h : BoundaryChartWithin n s x) {s'} (hs : s =ᶠ[𝓝 x] s') :
    BoundaryChartWithin n s' x := by
  obtain ⟨_,_,_,h⟩ := h
  exact ⟨_,_,_,h.congr_set hs .rfl⟩

/-- Sufficient criterion with a different model. -/
lemma halfWithin_of_chart {f : X → F} {g} {L : F →L[ℝ] ℝ}
    (h : LocalInverseWithin n f g s {z | 0 ≤ L z} x) (e : E ≃L[ℝ] F) :
    BoundaryChartWithin n s x :=
  ⟨_,_,L.comp e.toContinuousLinearMap, ((LocalInverseAt.cle e.symm).inv_preimage h.maps_mem).comp h⟩

lemma LocalInverseWithin.halfWithin_iff' {f : X → Y} {g} (h : LocalInverseWithin n f g s t x)
    (e : E ≃L[ℝ] F) :
    BoundaryChartWithin n s x ↔ BoundaryChartWithin n t (f x) := by
  constructor
  · intro hx; rw [← h.eq] at hx
    obtain ⟨_,_,_,hx⟩ := hx
    exact halfWithin_of_chart (hx.comp h.symm) e.symm
  · rintro ⟨_,_,_,hy⟩
    exact halfWithin_of_chart (hy.comp h) e

lemma LocalDiffeomorphismAt.halfAt_iff' {f : X → Y} (h : LocalDiffeomorphismAt n f x)
    (e : E ≃L[ℝ] F) :
    BoundaryChartAt n x ↔ BoundaryChartAt n (f x) :=
  h.choose_spec.localInverseWithin.halfWithin_iff' e

lemma halfAt_subtype {x : s} : BoundaryChartAt n x ↔ BoundaryChartWithin n s x.val :=
  (LocalInverseWithin.exists_subtype_val (z := x)).choose_spec.halfWithin_iff'
    (ContinuousLinearEquiv.refl ℝ E)

lemma half_subtype_open [HasBoundaryCharts X n] (hs : IsOpen s) : HasBoundaryCharts s n :=
  half_iff.mpr fun x => ((LocalDiffeomorphismAt.subtype_val (hs.mem_nhds x.2)).halfAt_iff'
    (ContinuousLinearEquiv.refl ℝ E)).mpr (HasBoundaryCharts.halfAt n _)

/-! ## Interior and products -/

private lemma inside_inv [RegularModel X n] [Unparameterized X] (h : InsideWithin s x) :
    LocalInverseWithin n (coord x) (inverseCoord x) s univ x := by
  have := reg_zero X n
  refine ⟨h.mem, (smoothAt_coord_self x).smoothWithin, (h.inside.smoothAt_inverseCoord).smoothWithin, .of_forall fun _ => trivial,
    ?_, ?_, ?_⟩
  · exact mem_nhdsWithin_of_mem_nhds (mem_of_superset h (mapsTo_invcoordOn x s))
  · exact mem_nhdsWithin_of_mem_nhds (mem_of_superset (chartSource_mem x) (fun _ => inverseCoord_coord_plain))
  · exact mem_nhdsWithin_of_mem_nhds (mem_of_superset h.inside (fun _ => coord_inverseCoord))

lemma InsideWithin.halfWithin [RegularModel X n] [Unparameterized X] (h : InsideWithin s x) :
    BoundaryChartWithin n s x :=
  ⟨coord x,inverseCoord x,0,by simpa using (inside_inv (n := n) h)⟩

lemma Inside.halfAt [RegularModel X n] [Unparameterized X] (h : Inside x) : BoundaryChartAt n x :=
  (insideWithin_univ.mpr h).halfWithin

instance (priority := 10) HasBoundaryCharts.ofFull [RegularModel X n] [Unparameterized X]
    [Boundaryless X] : HasBoundaryCharts X n :=
  half_iff.mpr fun x => (Boundaryless.inside x).halfAt

lemma BoundaryChartWithin.prod_inside [RegularModel Y n] [Unparameterized Y]
    (hx : BoundaryChartWithin n s x)
    (hy : InsideWithin t y) : BoundaryChartWithin n (s ×ˢ t) (x,y) := by
  obtain ⟨_,_,L,hx⟩ := hx
  have h := hx.prodMap (inside_inv hy)
  rw [prod_univ] at h
  exact ⟨_,_,L.comp (.fst ℝ E F),h⟩

lemma InsideWithin.prod_half [RegularModel X n] [Unparameterized X] (hx : InsideWithin s x)
    (hy : BoundaryChartWithin n t y) : BoundaryChartWithin n (s ×ˢ t) (x,y) := by
  obtain ⟨_,_,L,hy⟩ := hy
  have h := (inside_inv hx).prodMap hy
  rw [univ_prod] at h
  exact ⟨_,_,L.comp (.snd ℝ E F),h⟩

lemma BoundaryChartAt.prod_inside [RegularModel Y n] [Unparameterized Y]
    (hx : BoundaryChartAt n x) (hy : Inside y) :
    BoundaryChartAt n (x,y) := by
  rw [← halfWithin_univ, ← univ_prod_univ]
  exact BoundaryChartWithin.prod_inside hx (insideWithin_univ.mpr hy)

lemma Inside.prod_half [RegularModel X n] [Unparameterized X] (hx : Inside x)
    (hy : BoundaryChartAt n y) :
    BoundaryChartAt n (x,y) := by
  rw [← halfWithin_univ, ← univ_prod_univ]
  exact (insideWithin_univ.mpr hx).prod_half hy

lemma HasBoundaryCharts.prodFull [RegularModel Y n] [Unparameterized Y] [HasBoundaryCharts X n]
    [Boundaryless Y] : HasBoundaryCharts (X × Y) n :=
  half_iff.mpr fun p => (HasBoundaryCharts.halfAt n p.1).prod_inside (Boundaryless.inside p.2)

lemma Boundaryless.prodHalf [RegularModel X n] [Unparameterized X] [Boundaryless X]
    [HasBoundaryCharts Y n] : HasBoundaryCharts (X × Y) n :=
  half_iff.mpr fun p => (Boundaryless.inside p.1).prod_half (HasBoundaryCharts.halfAt n p.2)

/-! ## Linear half-spaces -/

private lemma functional_surj {L : E →L[ℝ] ℝ} (h : L ≠ 0) : Function.Surjective L := by
  obtain ⟨x,hx⟩ : ∃ x, L x ≠ 0 := by
    by_contra! hn
    exact h (ContinuousLinearMap.ext hn)
  exact fun a => ⟨(a / L x) • x, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hx]⟩

lemma interior_halfSpace {L : E →L[ℝ] ℝ} (h : L ≠ 0) (a : ℝ) :
    interior {z | a ≤ L z} = {z | a < L z} := by
  refine Subset.antisymm ?_ (interior_maximal (fun x hx => show a ≤ L x from le_of_lt hx)
    (isOpen_lt continuous_const L.continuous))
  intro x hx
  obtain ⟨v,hv⟩ := functional_surj h (-1)
  have hc : Continuous (fun r : ℝ => x + r • v) := by fun_prop
  have hm : ∀ᶠ r in 𝓝 (0:ℝ), a ≤ L (x + r • v) :=
    hc.continuousAt.eventually (show ∀ᶠ z in 𝓝 (x + (0:ℝ) • v), a ≤ L z by
      simpa using (eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp hx)))
  obtain ⟨r,hr,h⟩ :=
    ((eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)).and
      (hm.filter_mono nhdsWithin_le_nhds)).exists
  refine lt_of_le_of_lt h ?_
  simpa [map_add, map_smul, hv] using hr

private lemma interior_nonempty_halfSpace {L : E →L[ℝ] ℝ} (h : L ≠ 0) (a : ℝ) :
    (interior {z | a ≤ L z}).Nonempty := by
  obtain ⟨x,hx⟩ := functional_surj h (a+1)
  rw [interior_halfSpace h]
  exact ⟨x, show a < L x by simp [hx]⟩

lemma uniqueDiffOnLeaves_halfSpace (L : E →L[ℝ] ℝ) (a : ℝ) : UniqueDiffOnLeaves {z | a ≤ L z} := by
  by_cases h : L = 0
  · subst L; exact uniqueDiffOnLeaves_of_isOpen (by simp [isOpen_const])
  exact uniqueDiffOnLeaves_selfModel.mpr (uniqueDiffOn_convex (convex_halfSpace_ge L.isLinear a)
    (interior_nonempty_halfSpace h a))

lemma reg_subtype_convex {s : Set E} (hs : Convex ℝ s)
    (hi : s.Nonempty → (interior s).Nonempty) : RegularModel s n := by
  rcases s.eq_empty_or_nonempty with rfl|hne
  · exact reg_subtype_open isOpen_empty
  refine reg_subtype (uniqueDiffOnLeaves_selfModel.mpr (uniqueDiffOn_convex hs (hi hne))) ?_
  rw [hs.closure_interior_eq_closure_of_nonempty_interior (hi hne)]
  exact subset_closure

lemma reg_halfSpace (L : E →L[ℝ] ℝ) (a : ℝ) : RegularModel ↥({z | a ≤ L z} : Set E) n := by
  by_cases h : L = 0
  · subst L; exact reg_subtype_open (by simp [isOpen_const])
  exact reg_subtype_convex (convex_halfSpace_ge L.isLinear a)
    (fun _ => interior_nonempty_halfSpace h a)

private lemma translate (a z : E) : LocalInverseAt n (· - a) (· + a) z :=
  ⟨(Smooth.of_contDiff (contDiff_id.sub contDiff_const)).smoothAt,
   (Smooth.of_contDiff (contDiff_id.add contDiff_const)).smoothAt,
   .of_forall fun _ => sub_add_cancel .., .of_forall fun _ => add_sub_cancel_right ..⟩

private lemma localInverseWithin_halfSpace (L : E →L[ℝ] ℝ) (a : ℝ) {z} (hz : a ≤ L z) :
    ∃ K : E →L[ℝ] ℝ, LocalInverseWithin n (· - z) (· + z) {w | a ≤ L w} {w | 0 ≤ K w} z := by
  rcases hz.lt_or_eq with h|h
  · refine ⟨0,?_⟩
    simp only [zero_apply, le_refl, ofPred_true]
    refine (translate z z).localInverseWithin.congr_set ?_ .rfl
    exact eventuallyEqSet_iff.mpr ((L.continuous.continuousAt.eventually (lt_mem_nhds h)).mono
      fun _ hy => iff_of_true trivial (le_of_lt hy))
  · refine ⟨L,?_⟩
    have he : {w | a ≤ L w} = (· - z) ⁻¹' {w | 0 ≤ L w} := by ext; simp [map_sub,h]
    rw [he]
    exact (translate z z).preimage (by simp)

lemma halfWithin_halfSpace (L : E →L[ℝ] ℝ) (a : ℝ) {z} (hz : a ≤ L z) :
    BoundaryChartWithin n {w | a ≤ L w} z :=
  ⟨_,_,localInverseWithin_halfSpace L a hz⟩

lemma half_halfSpace (L : E →L[ℝ] ℝ) (a : ℝ) : HasBoundaryCharts ↥({z | a ≤ L z} : Set E) n :=
  half_iff.mpr fun z => halfAt_subtype.mpr (halfWithin_halfSpace L a z.2)

lemma BoundaryChartWithin.centered (h : BoundaryChartWithin n s x) :
    ∃ (f : X → E) (g : E → X) (L : E →L[ℝ] ℝ),
      LocalInverseWithin n f g s {z | 0 ≤ L z} x ∧ f x = 0 := by
  obtain ⟨_,_,L,h⟩ := h
  obtain ⟨_,hw⟩ := localInverseWithin_halfSpace (n := n) L 0 h.maps_mem
  exact ⟨_,_,_,hw.comp h, sub_self _⟩

lemma BoundaryChartAt.centered (h : BoundaryChartAt n x) :
    ∃ (f : X → E) (g : E → X) (L : E →L[ℝ] ℝ),
      LocalInverseWithin n f g univ {z | 0 ≤ L z} x ∧ f x = 0 :=
  BoundaryChartWithin.centered h

/-- Nonzero functionals differ by an isomorphism. -/
lemma exists_cle_functional {K L : E →L[ℝ] ℝ} (hK : K ≠ 0) (hL : L ≠ 0) :
    ∃ e : E ≃L[ℝ] E, ∀ x, L (e x) = K x := by
  obtain ⟨v,hKv,hLv⟩ : ∃ v, K v ≠ 0 ∧ L v ≠ 0 := by
    obtain ⟨x,hx⟩ := functional_surj hK 1
    obtain ⟨y,hy⟩ := functional_surj hL 1
    by_cases h : L x = 0
    · by_cases g : K y = 0
      · exact ⟨x+y, by simp [hx,g], by simp [hy,h]⟩
      · exact ⟨y,g,by simp [hy]⟩
    · exact ⟨x,by simp [hx],h⟩
  let f (K L : E →L[ℝ] ℝ) : E →L[ℝ] E :=
    ContinuousLinearMap.id ℝ E + ((L v)⁻¹ • (K-L)).smulRight v
  have he (K L : E →L[ℝ] ℝ) (x : E) :
      f K L x = x + ((L v)⁻¹ * (K x - L x)) • v := rfl
  have hf {K L : E →L[ℝ] ℝ} (hL : L v ≠ 0) (x : E) : L (f K L x) = K x := by
    rw [he, map_add, map_smul, smul_eq_mul]
    field_simp
    ring
  have hi {K L : E →L[ℝ] ℝ} (hK : K v ≠ 0) (hL : L v ≠ 0) :
      Function.LeftInverse (f L K) (f K L) := by
    intro x
    rw [he, hf hL, he, map_add, map_smul, smul_eq_mul, add_assoc, ← add_smul,
      add_eq_left]
    convert zero_smul ℝ v using 2
    field_simp
    ring
  exact ⟨.equivOfInverse (f K L) (f L K) (hi hKv hLv) (hi hLv hKv), hf hLv⟩

section

variable [RegularModel X 1] [RegularModel Y 1]

lemma LocalInverseWithin.halfWithin_iff {f : X → Y} {g} (h : LocalInverseWithin n f g s t x)
    (hn : 1 ≤ n) (hs : UniqueDiffWithinLeaf s x) (ht : UniqueDiffWithinLeaf t (f x)) :
    BoundaryChartWithin n s x ↔ BoundaryChartWithin n t (f x) :=
  h.halfWithin_iff' ((h.of_le hn).diffEquiv hs ht)

lemma LocalDiffeomorphismAt.halfAt_iff {f : X → Y} (h : LocalDiffeomorphismAt n f x) (hn : 1 ≤ n) :
    BoundaryChartAt n x ↔ BoundaryChartAt n (f x) :=
  h.halfAt_iff' (h.of_le hn).diffEquiv

variable [CompleteSpace E]

/-- Centered boundary chart with prescribed normal. -/
lemma BoundaryChartWithin.centered_of_boundary (h : BoundaryChartWithin n s x)
    (hn : 1 ≤ n) (hs : UniqueDiffWithinLeaf s x) (hx : ¬ InsideWithin s x) (L : E →L[ℝ] ℝ) (hL : L ≠ 0) :
    ∃ (f : X → E) (g : E → X), LocalInverseWithin n f g s {z | 0 ≤ L z} x ∧ f x = 0 := by
  obtain ⟨f,g,K,h,hf⟩ := h.centered
  have hK : K ≠ 0 := by
    rintro rfl
    have h' : LocalInverseWithin 1 f g s univ x := by simpa using h.of_le hn
    let e := h'.diffEquiv hs (uniqueDiffWithinLeaf_of_mem univ_mem)
    apply hx
    rw [← h'.eq]
    exact h'.inv_smoothWithin.insideWithin_target (insideWithin_univ.mpr (Boundaryless.inside _))
      e.symm.surjective h'.inv_maps
  obtain ⟨e,he⟩ := exists_cle_functional hK hL
  have hs : {z | 0 ≤ K z} = e ⁻¹' {z | 0 ≤ L z} := by ext; simp [he]
  rw [hs] at h
  exact ⟨_,_,((LocalInverseAt.cle e).preimage h.maps_mem).comp h, by simp [hf]⟩

lemma BoundaryChartAt.centered_of_boundary (h : BoundaryChartAt n x)
    (hn : 1 ≤ n) (hx : ¬ Inside x) (L : E →L[ℝ] ℝ) (hL : L ≠ 0) :
    ∃ (f : X → E) (g : E → X), LocalInverseWithin n f g univ {z | 0 ≤ L z} x ∧ f x = 0 :=
  BoundaryChartWithin.centered_of_boundary h hn (uniqueDiffWithinLeaf_of_mem univ_mem)
    (insideWithin_univ.not.mpr hx) L hL

end

/-! ## Intervals -/

instance (a : ℝ) : RegularModel (Ici a) n :=
  reg_subtype_convex (convex_Ici a) (by simp)

instance (a : ℝ) : RegularModel (Iic a) n :=
  reg_subtype_convex (convex_Iic a) (by simp)

instance (a b : ℝ) [h : Fact (a < b)] : RegularModel (Icc a b) n :=
  reg_subtype_convex (convex_Icc a b) (by simp [h.out])

instance (a b : ℝ) : RegularModel (Ico a b) n :=
  reg_subtype_convex (convex_Ico a b) (by simp)

instance (a b : ℝ) : RegularModel (Ioc a b) n :=
  reg_subtype_convex (convex_Ioc a b) (by simp)

instance (a b : ℝ) : RegularModel (Ioo a b) n := reg_subtype_open isOpen_Ioo
instance (a b : ℝ) : Boundaryless (Ioo a b) := full_subtype_open isOpen_Ioo
instance (a : ℝ) : RegularModel (Iio a) n := reg_subtype_open isOpen_Iio
instance (a : ℝ) : Boundaryless (Iio a) := full_subtype_open isOpen_Iio
instance (a : ℝ) : RegularModel (Ioi a) n := reg_subtype_open isOpen_Ioi
instance (a : ℝ) : Boundaryless (Ioi a) := full_subtype_open isOpen_Ioi

private lemma halfWithin_Ici {a z : ℝ} (hz : a ≤ z) : BoundaryChartWithin n (Ici a) z :=
  halfWithin_halfSpace (.id ℝ ℝ) a hz

private lemma halfWithin_Iic {a z : ℝ} (hz : z ≤ a) : BoundaryChartWithin n (Iic a) z := by
  simpa [Iic] using halfWithin_halfSpace (n := n) (z := z)
    (-ContinuousLinearMap.id ℝ ℝ) (-a) (neg_le_neg hz)

instance (a : ℝ) : HasBoundaryCharts (Ici a) n :=
  half_iff.mpr fun z => halfAt_subtype.mpr (halfWithin_Ici z.2)

instance (a : ℝ) : HasBoundaryCharts (Iic a) n :=
  half_iff.mpr fun z => halfAt_subtype.mpr (halfWithin_Iic z.2)

instance (a b : ℝ) : HasBoundaryCharts (Ico a b) n := by
  refine half_iff.mpr fun z => halfAt_subtype.mpr ((halfWithin_Ici z.2.1).congr ?_)
  rw [eventuallyEqSet_iff]
  filter_upwards [gt_mem_nhds z.2.2] with _ h using (and_iff_left h).symm

instance (a b : ℝ) : HasBoundaryCharts (Ioc a b) n := by
  refine half_iff.mpr fun z => halfAt_subtype.mpr ((halfWithin_Iic z.2.2).congr ?_)
  rw [eventuallyEqSet_iff]
  filter_upwards [lt_mem_nhds z.2.1] with _ h using (and_iff_right h).symm

instance (a b : ℝ) [h : Fact (a < b)] : HasBoundaryCharts (Icc a b) n := by
  refine half_iff.mpr fun z => halfAt_subtype.mpr ?_
  rcases z.2.1.lt_or_eq with hz|hz
  · apply (halfWithin_Iic z.2.2).congr
    rw [eventuallyEqSet_iff]
    filter_upwards [lt_mem_nhds hz] with _ h using (and_iff_right h.le).symm
  · apply (halfWithin_Ici z.2.1).congr
    rw [eventuallyEqSet_iff]
    filter_upwards [gt_mem_nhds (hz ▸ h.out : z.val < b)] with _ h using (and_iff_left h.le).symm

end Yamabe.Manifolds

end

end OAI
