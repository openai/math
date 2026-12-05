module
public import OAI.Yamabe.Manifolds.ChartCalculus
import Mathlib.Analysis.Calculus.TangentCone.Prod

namespace OAI

/-! # Products and parameters -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Yamabe.Manifolds

-- General section variables. Retained instance arguments are often helpful for inference.
variable {X E : Type*} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Y F : Type*} [TopologicalSpace Y] [Space Y] [Model Y F]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Z G : Type*} [TopologicalSpace Z] [Space Z] [Model Z G]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {m n : ℕ∞} {x y : X} {s : Set X}

variable {P : Type*} [TopologicalSpace P]

/-! ## Products -/

section
omit [NormedAddCommGroup E] [NormedSpace ℝ E]
omit [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma coord_prod (p : X × Y) : coord p = Prod.map (coord p.1) (coord p.2) := rfl

lemma chartSource_prod (p : X × Y) : chartSource p = chartSource p.1 ×ˢ chartSource p.2 :=
  Set.ext fun _ => Prod.ext_iff

lemma leafTargetOn_prod (p : X × Y) (s : Set X) (t : Set Y) :
    leafTargetOn p (s ×ˢ t) = leafTargetOn p.1 s ×ˢ leafTargetOn p.2 t := by
  have hl : leafSet p = leafSet p.1 ×ˢ leafSet p.2 := Set.ext fun _ => Prod.ext_iff
  rw [leafTargetOn, chartSource_prod, hl, prod_inter_prod, prod_inter_prod,
    coord_prod, prodMap_image_prod]; rfl

lemma coord_leafImage_prod (p q : X × Y) :
    coord p '' (chartSource p ∩ leafSet q) =
      (coord p.1 '' (chartSource p.1 ∩ leafSet q.1)) ×ˢ (coord p.2 '' (chartSource p.2 ∩ leafSet q.2)) := by
  have hl : leafSet q = leafSet q.1 ×ˢ leafSet q.2 := Set.ext fun _ => Prod.ext_iff
  rw [chartSource_prod, hl, prod_inter_prod, coord_prod, prodMap_image_prod]

lemma leafTarget_prod (p : X × Y) : leafTarget p = leafTarget p.1 ×ˢ leafTarget p.2 :=
    coord_leafImage_prod p p

end

lemma UniqueDiffWithinLeaf.prod {y : Y} {t : Set Y} (hs : UniqueDiffWithinLeaf s x)
    (ht : UniqueDiffWithinLeaf t y) :
    UniqueDiffWithinLeaf (s ×ˢ t) (x,y) := by
  rw [UniqueDiffWithinLeaf, leafTargetOn_prod]
  exact UniqueDiffWithinAt.prod hs ht

lemma UniqueDiffOnLeaves.prod {t : Set Y} (hs : UniqueDiffOnLeaves s)
    (ht : UniqueDiffOnLeaves t) : UniqueDiffOnLeaves (s ×ˢ t) :=
  fun ⟨_,_⟩ h => (hs.uniqueDiffWithinLeaf h.1).prod (ht.uniqueDiffWithinLeaf h.2)

section
omit [NormedSpace ℝ E] [NormedSpace ℝ F]

lemma inside_prod {p : X × Y} : Inside p ↔ Inside p.1 ∧ Inside p.2 := by
  rw [Inside, leafTarget_prod]
  exact prod_mem_nhds_iff

instance Boundaryless.prod [Boundaryless X] [Boundaryless Y] : Boundaryless (X × Y) :=
  ⟨fun _ => inside_prod.mpr ⟨inside _,inside _⟩⟩

end

/-- Auxiliary constructor for inverse chart on products/projective models. -/
lemma smoothOn_back_projected [RegularModel X n] (z : Z) (g : Z → X)
    (hm : MapsTo g (chartSource z) (chartSource (g z)))
    {p : Space.parameters Z → Space.parameters X} (hp : Continuous p)
    {e : G → E} (he : Smooth n e)
    (hgp : ∀ w, p (Space.parameter w) = Space.parameter (g w))
    (hge : ∀ w, e (coord z w) = coord (g z) (g w)) :
    SmoothOn n (fun w => fromCoords (g z) (Param.mk (p (Param.val w.1))) (e w.2)) (chartImage z) := by
  let p' : Param (Space.parameters Z) → Param (Space.parameters X) := p
  let f := Prod.map p' e
  have h : MapsTo f (chartImage z) (chartImage (g z)) := by
    rintro _ ⟨w,hw,rfl⟩
    exact ⟨_, hm hw, Prod.ext (hgp w).symm (hge w).symm⟩
  have hp' : Smooth n p' := smooth_reparam hp
  intro w hw
  have hf : SmoothWithin n f (chartImage z) w :=
    ((hp' w.1).comp_smoothWithin smoothWithin_id.fst).prodMk ((he w.2).comp_smoothWithin smoothWithin_id.snd)
  exact (RegularModel.smoothOn_chartInverse (g z) (f w) (h hw)).comp hf h

instance RegularModel.prod [RegularModel X n] [RegularModel Y n] : RegularModel (X × Y) n where
  mem z := by rw [chartSource_prod]; exact ⟨RegularModel.mem n _, RegularModel.mem n _⟩
  isOpen z := by rw [chartSource_prod]; exact (RegularModel.isOpen n _).prod (RegularModel.isOpen n _)
  leftInv z w hw := by
    rw [chartSource_prod] at hw
    exact Prod.ext (RegularModel.leftInv n z.1 hw.1) (RegularModel.leftInv n z.2 hw.2)
  smoothOn_coord z w hw := by
    rw [chartSource_prod] at hw
    exact ((smoothAt_coord hw.1).comp_smoothWithin smoothWithin_id.fst).prodMk ((smoothAt_coord hw.2).comp_smoothWithin smoothWithin_id.snd)
  smoothOn_chartInverse z w hw :=
    (smoothOn_back_projected (n := n) z Prod.fst (by rw [chartSource_prod]; exact fun _ h => h.1)
      continuous_fst (e := Prod.fst) (by intro w; exact smoothWithin_id.fst)
      (fun _ => rfl) (fun _ => rfl) w hw).prodMk
    (smoothOn_back_projected (n := n) z Prod.snd (by rw [chartSource_prod]; exact fun _ h => h.2)
      continuous_snd (e := Prod.snd) (by intro w; exact smoothWithin_id.snd)
      (fun _ => rfl) (fun _ => rfl) w hw)
  uniqueDiff z w := by
    rw [coord_leafImage_prod]
    exact (RegularModel.uniqueDiff n _ _).prod (RegularModel.uniqueDiff n _ _)
  denseInterior z w := by
    rw [coord_leafImage_prod, interior_prod_eq, closure_prod_eq]
    exact prod_mono (RegularModel.denseInterior n _ _) (RegularModel.denseInterior n _ _)

/-! ## Product differentiation -/

section
variable [RegularModel X 1] [RegularModel Y 1] [RegularModel Z 1]
  {f : X → Y} {g : X → Z} {h : X → Y × Z}

lemma diffWithin_prodMk (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hf : SmoothWithin 1 f s x)
    (hg : SmoothWithin 1 g s x) :
    diffWithin (fun x => (f x,g x)) s x =
      (diffWithin f s x).prod (diffWithin g s x) :=
  diffWithin_eq (hs.uniqueDiffWithinLeaf hx) (hf.hasFDerivWithinAt_inChart.prodMk hg.hasFDerivWithinAt_inChart)

lemma diff_prodMk (hf : SmoothAt 1 f x) (hg : SmoothAt 1 g x) :
    diff (fun x => (f x,g x)) x = (diff f x).prod (diff g x) :=
  diffWithin_prodMk (mem_univ _) uniqueDiffOnLeaves_univ hf hg

lemma diffWithin_fst (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hh : SmoothWithin 1 h s x) :
    diffWithin (fun x => (h x).1) s x =
      (ContinuousLinearMap.fst ℝ F G).comp (diffWithin h s x) :=
  diffWithin_eq (hs.uniqueDiffWithinLeaf hx) hh.hasFDerivWithinAt_inChart.fst

lemma diff_fst (hh : SmoothAt 1 h x) :
    diff (fun x => (h x).1) x =
      (ContinuousLinearMap.fst ℝ F G).comp (diff h x) :=
  diffWithin_fst (mem_univ _) uniqueDiffOnLeaves_univ hh

lemma diffWithin_snd (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hh : SmoothWithin 1 h s x) :
    diffWithin (fun x => (h x).2) s x =
      (ContinuousLinearMap.snd ℝ F G).comp (diffWithin h s x) :=
  diffWithin_eq (hs.uniqueDiffWithinLeaf hx) hh.hasFDerivWithinAt_inChart.snd

lemma diff_snd (hh : SmoothAt 1 h x) :
    diff (fun x => (h x).2) x =
      (ContinuousLinearMap.snd ℝ F G).comp (diff h x) :=
  diffWithin_snd (mem_univ _) uniqueDiffOnLeaves_univ hh

lemma diffWithin_prod1 {t : Set (X × Y)} {z} (hz : z ∈ t) (ht : UniqueDiffOnLeaves t) :
    diffWithin Prod.fst t z = .fst ℝ E F := by
  have h := diffWithin_fst hz ht smoothWithin_id
  rw [diffWithin_id hz ht] at h
  exact h

lemma diff_prod1 (z : X × Y) : diff Prod.fst z = .fst ℝ E F :=
  diffWithin_prod1 (mem_univ _) uniqueDiffOnLeaves_univ

lemma diffWithin_prod2 {t : Set (X × Y)} {z} (hz : z ∈ t) (ht : UniqueDiffOnLeaves t) :
    diffWithin Prod.snd t z = .snd ℝ E F := by
  have h := diffWithin_snd hz ht smoothWithin_id
  rw [diffWithin_id hz ht] at h
  exact h

lemma diff_prod2 (z : X × Y) : diff Prod.snd z = .snd ℝ E F :=
  diffWithin_prod2 (mem_univ _) uniqueDiffOnLeaves_univ

end

section
variable [RegularModel X 1] [RegularModel Y 1] [RegularModel Z 1] {y : Y} {t : Set Y} {f : X × Y → Z}

lemma diffWithin_inl (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (y : Y) :
    diffWithin (fun x => (x,y)) s x = .inl ℝ E F := by
  have h := diffWithin_prodMk hx hs smoothWithin_id (smoothWithin_const (y := y))
  rw [diffWithin_id hx hs, diffWithin_const] at h
  exact h

lemma diffWithin_inr (hy : y ∈ t) (ht : UniqueDiffOnLeaves t) (x : X) :
    diffWithin (Prod.mk x) t y = .inr ℝ E F := by
  have h := diffWithin_prodMk hy ht (smoothWithin_const (y := x)) smoothWithin_id
  rw [diffWithin_id hy ht, diffWithin_const] at h
  exact h

lemma diffWithin_left (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hy : y ∈ t)
    (hf : SmoothWithin 1 f (s ×ˢ t) (x,y)) :
    diffWithin (fun x => f (x,y)) s x =
      (diffWithin f (s ×ˢ t) (x,y)).comp (.inl ℝ E F) := by
  rw [← diffWithin_inl hx hs y]
  exact diffWithin_comp (f := fun x => (x,y)) hx hs hf (smoothWithin_id.prodMk smoothWithin_const)
    (fun _ h => ⟨h,hy⟩)

lemma diffWithin_right (hy : y ∈ t) (ht : UniqueDiffOnLeaves t) (hx : x ∈ s)
    (hf : SmoothWithin 1 f (s ×ˢ t) (x,y)) :
    diffWithin (fun y => f (x,y)) t y =
      (diffWithin f (s ×ˢ t) (x,y)).comp (.inr ℝ E F) := by
  rw [← diffWithin_inr hy ht x]
  exact diffWithin_comp (f := Prod.mk x) hy ht hf (smoothWithin_const.prodMk smoothWithin_id)
    (fun _ h => ⟨hx,h⟩)

lemma diff_left (hf : SmoothAt 1 f (x,y)) :
    diff (fun x => f (x,y)) x = (diff f (x,y)).comp (.inl ℝ E F) := by
  have h := diffWithin_left (mem_univ x) uniqueDiffOnLeaves_univ (mem_univ y) hf.smoothWithin
  rwa [univ_prod_univ] at h

lemma diff_right (hf : SmoothAt 1 f (x,y)) :
    diff (fun y => f (x,y)) y = (diff f (x,y)).comp (.inr ℝ E F) := by
  have h := diffWithin_right (mem_univ y) uniqueDiffOnLeaves_univ (mem_univ x) hf.smoothWithin
  rwa [univ_prod_univ] at h

end

/-! ## Parameters -/

variable {p : Param P × X} {t : Set (Param P × X)}

section
omit [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma chartSource_param (p : Param P × X) : chartSource p = Prod.snd ⁻¹' chartSource p.2 :=
  Set.ext fun _ => Prod.ext_iff.trans (and_iff_right rfl)

lemma coord_leafImage_param (p q : Param P × X) :
    coord p '' (chartSource p ∩ leafSet q) = coord p.2 '' (chartSource p.2 ∩ leafSet q.2) := by
  rw [chartSource_param]
  apply Subset.antisymm
  · rintro _ ⟨z,⟨hz,hl⟩,rfl⟩
    exact ⟨z.2,⟨hz,congrArg Prod.snd hl⟩,rfl⟩
  · rintro _ ⟨y,⟨hy,hl⟩,rfl⟩
    exact ⟨(q.1,y),⟨hy,Prod.ext rfl hl⟩,rfl⟩

lemma leafTarget_param (p : Param P × X) : leafTarget p = leafTarget p.2 :=
  coord_leafImage_param p p

lemma leafTargetOn_param (p : Param P × X) (t : Set (Param P × X)) :
    leafTargetOn p t = leafTargetOn p.2 (Prod.mk p.1 ⁻¹' t) := by
  rw [leafTargetOn, leafTargetOn, chartSource_param]
  apply Subset.antisymm
  · rintro _ ⟨⟨a,y⟩,⟨⟨hy,hl⟩,ht⟩,rfl⟩
    have : a = p.1 := congrArg Prod.fst hl
    subst a
    exact ⟨y,⟨⟨hy,congrArg Prod.snd hl⟩,ht⟩,rfl⟩
  · rintro _ ⟨y,⟨⟨hy,hl⟩,ht⟩,rfl⟩
    exact ⟨(p.1,y),⟨⟨hy,Prod.ext rfl hl⟩,ht⟩,rfl⟩

end

omit [NormedSpace ℝ E] in
lemma inside_param : Inside p ↔ Inside p.2 := by rw [Inside, leafTarget_param]; rfl

omit [NormedSpace ℝ E] in
instance Boundaryless.param [Boundaryless X] : Boundaryless (Param P × X) :=
  ⟨fun _ => inside_param.mpr (inside _)⟩

lemma uniqueDiffWithinLeaf_param : UniqueDiffWithinLeaf t p ↔ UniqueDiffWithinLeaf
    (Prod.mk p.1 ⁻¹' t) p.2 := by rw [UniqueDiffWithinLeaf, leafTargetOn_param]; rfl

lemma uniqueDiffOnLeaves_param : UniqueDiffOnLeaves t ↔ ∀ a, UniqueDiffOnLeaves (Prod.mk a ⁻¹' t) :=
  ⟨fun h a y hy => uniqueDiffWithinLeaf_param.mp (h (a,y) hy),
    fun h _ hp => uniqueDiffWithinLeaf_param.mpr (h _ _ hp)⟩

lemma UniqueDiffOnLeaves.slice (ht : UniqueDiffOnLeaves t) (a : Param P) : UniqueDiffOnLeaves
    (Prod.mk a ⁻¹' t) :=
  uniqueDiffOnLeaves_param.mp ht a

lemma UniqueDiffOnLeaves.param_prod (hs : UniqueDiffOnLeaves s) (u : Set (Param P)) :
    UniqueDiffOnLeaves (u ×ˢ s) := by
  rintro ⟨a,y⟩ ⟨ha,hy⟩
  rw [uniqueDiffWithinLeaf_param, mk_preimage_prod_right ha]
  exact hs y hy

instance RegularModel.param [RegularModel X n] : RegularModel (Param P × X) n where
  mem p := by rw [chartSource_param]; exact RegularModel.mem n _
  isOpen p := by rw [chartSource_param]; exact (RegularModel.isOpen n _).preimage continuous_snd
  leftInv p q h := by rw [chartSource_param] at h; exact Prod.ext rfl (RegularModel.leftInv n p.2 h)
  smoothOn_coord p q h := by
    rw [chartSource_param] at h
    exact (smoothAt_coord (x := p.2) h).comp_smoothWithin smoothWithin_id.snd
  smoothOn_chartInverse p w h := by
    let f : Param (P × Space.parameters X) → Param P := fun p => p.1
    have hf : Smooth n f := smooth_reparam continuous_fst
    exact ((hf w.1).comp_smoothWithin smoothWithin_id.fst).prodMk
      (smoothOn_back_projected p Prod.snd (by rw [chartSource_param]; exact fun _ h => h)
        continuous_snd (e := id) (by intro; exact smoothAt_id)
        (fun _ => rfl) (fun _ => rfl) w h)
  uniqueDiff p q := by rw [coord_leafImage_param]; exact RegularModel.uniqueDiff n _ _
  denseInterior p q := by rw [coord_leafImage_param]; exact RegularModel.denseInterior n _ _

lemma diffWithin_param (f : Param P × X → Y) (t : Set (Param P × X)) (p : Param P × X) :
    diffWithin f t p = diffWithin (fun x => f (p.1,x)) (Prod.mk p.1 ⁻¹' t) p.2 := by
  rw [diffWithin, leafTargetOn_param]; rfl

lemma diff_param (f : Param P × X → Y) (p : Param P × X) :
    diff f p = diff (fun x => f (p.1,x)) p.2 := diffWithin_param ..

lemma diffWithin_param_prod (f : Param P × X → Y) (s : Set X)
    {u : Set (Param P)} (h : p.1 ∈ u) :
    diffWithin f (u ×ˢ s) p = diffWithin (fun x => f (p.1,x)) s p.2 := by
  rw [diffWithin_param, mk_preimage_prod_right h]

lemma diffWithin_paramMk (f : X → Param P) (g : X → Y) (s : Set X) (x : X) :
    diffWithin (fun x => (f x,g x)) s x = diffWithin g s x := rfl

lemma diffWithin_paramSnd (f : X → Param P × Y) (s : Set X) (x : X) :
    diffWithin (fun x => (f x).2) s x = diffWithin f s x := rfl

/-! ## Chart differential -/

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma chartImage_slice (x y : X) :
    (Prod.mk (fullChart x y).1 ⁻¹' chartImage x) =
      coord x '' (chartSource x ∩ leafSet y) := by
  ext z
  constructor
  · rintro ⟨w, hw, h⟩
    exact ⟨w, ⟨hw, congrArg Prod.fst h⟩, congrArg Prod.snd h⟩
  · rintro ⟨w, ⟨hw,hl⟩, rfl⟩
    exact ⟨w, hw, Prod.ext hl rfl⟩

lemma uniqueDiffOnLeaves_chartImage [RegularModel X 0] (x : X) : UniqueDiffOnLeaves
    (chartImage x) := by
  rintro _ ⟨y,hy,rfl⟩
  apply uniqueDiffWithinLeaf_param.mpr
  rw [chartImage_slice, uniqueDiffWithinLeaf_selfModel]
  exact RegularModel.uniqueDiff 0 _ _ _ ⟨y, ⟨hy,rfl⟩, rfl⟩

lemma diffWithin_fullChart (x : X) : diffWithin (fullChart x) = diffWithin (coord x) := rfl

section
variable [RegularModel X 1]

lemma chartInverse_diff_comp (hy : y ∈ chartSource x) :
    (diffWithin (chartInverse x) (chartImage x) (fullChart x y)).comp (diff (coord x) y) = .id ℝ E := by
  have h := diffWithin_comp hy (uniqueDiffOnLeaves_chartSource x)
    (RegularModel.smoothOn_chartInverse x (fullChart x y) ⟨_,hy,rfl⟩) (smoothOn_fullChart x _ hy) (fun _ h => ⟨_,h,rfl⟩)
  rw [diffWithin_congr_on (f := chartInverse x ∘ fullChart x) (g := id) hy
      (fun _ h => chartInverse_fullChart h),
    diffWithin_id hy (uniqueDiffOnLeaves_chartSource _), diffWithin_of_mem _ ((isOpen_chartSource x).mem_nhds hy)] at h
  exact h.symm

lemma coord_diff_comp (hy : y ∈ chartSource x) :
    (diff (coord x) y).comp (diffWithin (chartInverse x) (chartImage x) (fullChart x y)) = .id ℝ E := by
  have hy' : fullChart x y ∈ chartImage x := ⟨_,hy,rfl⟩
  have h := diffWithin_comp_smoothAt hy' (uniqueDiffOnLeaves_chartImage _)
    (smoothAt_fullChart (mapsTo_chartInverse _ hy')) (RegularModel.smoothOn_chartInverse x _ hy')
  rw [diffWithin_congr_on (f := fullChart x ∘ chartInverse x) (g := id) hy'
      (fun _ h => fullChart_chartInverse h),
    diffWithin_id hy' (uniqueDiffOnLeaves_chartImage _), chartInverse_fullChart hy] at h
  exact h.symm

/-- Chart differential as a continuous linear automorphism. -/
def coordDiff (x : X) (hy : y ∈ chartSource x) : E ≃L[ℝ] E :=
  .equivOfInverse (diff (coord x) y) (diffWithin (chartInverse x) (chartImage x) (fullChart x y))
    (ContinuousLinearMap.ext_iff.mp (chartInverse_diff_comp hy))
    (ContinuousLinearMap.ext_iff.mp (coord_diff_comp hy))

lemma coe_coordDiff (hy : y ∈ chartSource x) :
    (coordDiff x hy : E →L[ℝ] E) = diff (coord x) y := rfl

lemma coe_coordDiff_symm (hy : y ∈ chartSource x) :
    ((coordDiff x hy).symm : E →L[ℝ] E) = diffWithin (chartInverse x) (chartImage x) (fullChart x y) := rfl

lemma coe_coordDiff_symm_leaf (hy : y ∈ chartSource x) :
    ((coordDiff x hy).symm : E →L[ℝ] E) =
      diffWithin (fromCoords x (fullChart x y).1) (coord x '' (chartSource x ∩ leafSet y)) (coord x y) := by
  rw [coe_coordDiff_symm, diffWithin_param, chartImage_slice]
  rfl

lemma coe_coordDiff_symm_plain [Unparameterized X] (hy : y ∈ chartSource x) :
    ((coordDiff x hy).symm : E →L[ℝ] E) =
      diffWithin (inverseCoord x) (leafTarget x) (coord x y) := by
  have h : (fullChart x y).1 = (fullChart x x).1 := Unparameterized.leaf y x
  rw [coe_coordDiff_symm_leaf, h, leafTarget, leafSet_plain, leafSet_plain]
  rfl

end

end Yamabe.Manifolds

end

end

end OAI
