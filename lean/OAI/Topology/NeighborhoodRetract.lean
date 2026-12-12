import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.Normed.Module.Complemented
import OAI.Geometry.Skein.Separator
import OAI.Topology.AlexanderSpanier.Cohomology

/-!
Compact spaces admitting local Euclidean extension charts are neighborhood retracts with finite
cohomology. Regular sublevel sets on smooth surfaces admit such charts.
-/

/-! ## Finite homology without triangles -/

namespace OAI.Topology.NeighborhoodRetract

open Function Set _root_.Topology TopologicalSpace Filter Metric
noncomputable section

open AlexanderSpanier

variable (X : Type) [TopologicalSpace X]

def HasExtensionCharts (d : ℕ) : Prop := ∀ x : X, ∃ K ∈ 𝓝 x, IsClosed K ∧ TietzeExtension.{0} K ∧
    ∃ f : C(K, (Fin d → ℝ)), Injective f

variable {X} {d : ℕ}

section
variable {E : Type} [MetrizableSpace X] [TopologicalSpace E] [NormalSpace E]

omit [MetrizableSpace X] in
lemma extend_one_chart (g : E → X) {A K : Set E} {T : Set X} [TietzeExtension.{0} T]
    (ha : IsClosed A) (he : IsClosed K) (_h : K ⊆ A) (p : MapsTo g K (interior T))
    (hg : ContinuousOn g A) :
    ∃ (B : Set E) (f : E → X), IsClosed B ∧ A ⊆ B ∧ K ⊆ interior B ∧ EqOn g f A ∧
      ContinuousOn f B := by
  classical
  let U := A ∩ g ⁻¹' (interior T)ᶜ
  have hc : IsClosed U := hg.preimage_isClosed_of_isClosed ha isOpen_interior.isClosed_compl
  obtain ⟨V, hV, hK, e⟩ := normal_exists_closure_subset he hc.isOpen_compl (show K ⊆ Uᶜ from
    fun x hx ⟨_, l⟩ => l (p hx))
  let a : C((A ∩ closure V : Set E), T) := {
    toFun := fun x => ⟨g x, by
      apply interior_subset
      by_contra m; exact (e x.prop.2) (show x.val ∈ U from ⟨x.prop.1, m⟩)⟩
    continuous_toFun := IsInducing.subtypeVal.continuous_iff.mpr (continuousOn_iff_continuous_domRestrict.mp (hg.mono inter_subset_left)) }
  obtain ⟨f, hf⟩ := a.exists_restrict_eq (ha.inter isClosed_closure)
  let w : E → X := Subtype.val ∘ f
  let r := A.piecewise g w
  have l : EqOn r g A := fun x hx => ite_eq_left hx
  have b : EqOn r w (closure V) := by
    intro x hx; by_cases hu : x ∈ A
    · exact (l hu).trans (congrArg (fun (z : C((A ∩ closure V : Set E), T)) => (z
              (⟨x, hu, hx⟩ : _)).val) hf).symm
    exact ite_eq_right hu
  refine ⟨_, r, ha.union isClosed_closure, subset_union_left,
    hK.trans (interior_maximal (subset_closure.trans subset_union_right) hV), l.symm,
    (hg.congr l).union_of_isClosed ((continuous_subtype_val.comp f.continuous).continuousOn.congr b) ha isClosed_closure⟩

-- Compact embedding (also builds neighborhood retraction along any embedding).
variable [CompactSpace X] (L : HasExtensionCharts X d)
include L

private lemma exists_finite_chartCover :
    ∃ (K : X → Set X), (∀ i, IsClosed (K i)) ∧ (∀ i, TietzeExtension.{0} (K i)) ∧
    (∀ i : X, ∃ f : C(K i, (Fin d → ℝ)), Injective f) ∧
    ∃ (W : X → Set X) (I : Finset X), (∀ i, IsClosed (W i)) ∧ (∀ i, W i ⊆ interior (K i)) ∧
    univ ⊆ ⋃ i ∈ I, W i := by
  choose K hn hc he h using L
  choose W hW r R using fun x => exists_mem_nhds_isClosed_subset (interior_mem_nhds.mpr (hn x))
  obtain ⟨I, -, hI⟩ := isCompact_univ.elim_nhds_subcover W (fun i _ => hW i)
  exact ⟨K, hc, he, h, W, I, r, R, hI⟩

theorem exists_euclideanEmbedding :
    ∃ (I : Finset X) (f : C(X, I → (ℝ × (Fin d → ℝ)))), Injective f := by
  let := metrizableSpaceMetric X
  obtain ⟨K, hK, -, k, W, I, -, w, r⟩ := exists_finite_chartCover L
  choose f F using k
  choose g H using fun i => ContinuousMap.exists_restrict_eq (hK i) (f i)
  refine ⟨I, ⟨fun x i => (infDist x (K i.val), g i.val x), continuous_pi (fun i =>
    (continuous_infDist_pt _).prodMk (g i.val).continuous)⟩, ?_⟩
  intro x y e
  obtain ⟨i, hi, h⟩ := mem_iUnion₂.mp (r (mem_univ x))
  have hx := interior_subset (w i h)
  have E := congrFun e (⟨i, hi⟩ : I)
  change (infDist x _, g i x) = (infDist y _, g i y) at E
  have hy : y ∈ K i :=
    ((hK i).mem_iff_infDist_zero ⟨x, hx⟩).mpr ((congrArg Prod.fst E.symm).trans
        (infDist_zero_of_mem hx))
  refine congrArg Subtype.val (F i (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) ?_)
  rw [← H]; exact congrArg Prod.snd E

lemma exists_neighborhood_retraction [Nonempty X] [T2Space E] (i : X → E) (e : IsEmbedding i) :
    ∃ (A : Set E) (g : E → X), range i ⊆ interior A ∧ ContinuousOn g A ∧ LeftInverse g i := by
  classical
  have r := Function.leftInverse_invFun e.injective
  have t := e.continuous.isClosedEmbedding e.injective
  have hc : ContinuousOn (invFun i) (range i) := by
    apply (e.isInducing.continuousOn_iff).mpr
    exact continuousOn_id.congr (fun _ ⟨x, e⟩ => e ▸ congrArg _ (r x))
  obtain ⟨K, -, hK, -, W, I, hW, w, v⟩ := exists_finite_chartCover L
  have work (J : Finset X) : ∃ (B : Set E) (g : E → X), IsClosed B ∧ range i ⊆ B ∧ LeftInverse g i ∧
      ContinuousOn g B ∧ ∀ j ∈ J, i '' W j ⊆ interior B := by
    induction J using Finset.induction with
    | empty => exact ⟨_,_,t.isClosed_range,Subset.rfl, r,hc,by simp⟩
    | insert j J _ ih =>
      obtain ⟨B, g, H, s, l, t', u⟩ := ih
      have := hK j
      obtain ⟨B', g', h', b, p, a, c⟩ :=
        extend_one_chart g H (t.isClosedMap (W j) (hW j)) ((image_subset_range _ _).trans s)
        (show MapsTo g (i '' W j) (interior (K j)) from fun _ ⟨x, hx, e⟩ => e ▸ (l x).symm ▸ w _ hx) t'
      exact ⟨B', g', h', s.trans b, fun x => (a (s (mem_range_self _))).symm.trans (l x), c,
          fun i hi =>
        (Finset.mem_insert.mp hi).elim (fun e => e ▸ p) fun e => (u _ e).trans (interior_mono b)⟩
  obtain ⟨B, g, -, -, l, t, u⟩ := work I
  refine ⟨B, g, fun _ ⟨x, h⟩ => ?_, t, l⟩; obtain ⟨j, e, w⟩ := mem_iUnion₂.mp (v (mem_univ x)); exact u j e ⟨x, w, h⟩

end

-- Finite unions of compact convex spaces.
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

omit [ProperSpace E] in
lemma finiteCohomology_union_convex {ι : Type} (I : Finset ι) (K : ι → Set E)
    (h : ∀ i ∈ I, IsCompact (K i)) (hc : ∀ i ∈ I, Convex ℝ (K i)) :
    FiniteCohomology (⋃ i ∈ I, K i) := by
  classical
  have H (K : Set E) (h : IsCompact K) (hc : Convex ℝ K) : FiniteCohomology K := by
    rcases K.eq_empty_or_nonempty with e|e
    · subst K; exact (@hasEuler_empty (↑(∅ : Set E)) _ _).1
    exact (hasEuler_convex h hc e).1
  induction I using Finset.induction generalizing K with
  | empty => rw [show (⋃ i ∈ (∅ : Finset ι), K i)=∅ by simp]; exact (@hasEuler_empty (↑(∅ : Set E)) _ _).1
  | insert j I e ih =>
    rw [Finset.set_biUnion_insert]
    have a := h j (Finset.mem_insert_self ..)
    have b := hc j (Finset.mem_insert_self ..)
    replace h := fun i (hi : i ∈ I) => h i (Finset.mem_insert_of_mem hi)
    replace hc := fun i (hi : i ∈ I) => hc i (Finset.mem_insert_of_mem hi)
    have s : HasEuler (K j ∩ ⋃ i ∈ I, K i : Set E) (χ _) := ⟨by
      rw [show K j ∩ (⋃ i ∈ I, K i) = ⋃ i ∈ I, (K j ∩ K i) by simp_rw [inter_iUnion]]
      exact ih (fun i => K j ∩ K i) (fun i hi => a.inter_right (h i hi).isClosed) (fun i hi => b.inter (hc i hi)), rfl⟩
    exact (hasEuler_union a (I.isCompact_biUnion h) ⟨H _ a b, rfl⟩ ⟨ih K h hc, rfl⟩ s).1

end

variable [MetrizableSpace X] [CompactSpace X] (L : HasExtensionCharts X d)

include L in
theorem finiteCohomology_of_extensionCharts : FiniteCohomology X := by
  classical
  rcases isEmpty_or_nonempty X with e|e
  · exact (@hasEuler_empty X _ e).1
  obtain ⟨I, f, inj⟩ := exists_euclideanEmbedding L
  have i := (f.continuous.isClosedEmbedding inj).isEmbedding
  obtain ⟨A, g, r, hg, l⟩ := exists_neighborhood_retraction L f i
  let E := (I → (ℝ × (Fin d → ℝ)))
  choose ε pos he using fun x => Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp (r (mem_range_self x)))
  let K (x : X) := closedBall (f x) (ε x/2)
  have a (x : X) : f x ∈ interior (K x) :=
    (interior_maximal ball_subset_closedBall isOpen_ball) (mem_ball_self (half_pos (pos x)))
  obtain ⟨J, hJ⟩ :=
    (isCompact_range f.continuous).elim_finite_subcover (fun i => interior (K i))
      (fun _ => isOpen_interior)
    (show range f ⊆ ⋃ i, interior (K i) from fun _ ⟨x, hx⟩ => hx ▸ (mem_iUnion.mpr ⟨x, a x⟩))
  have w :=
    iUnion₂_subset (s := fun x (_ : x ∈ J) => K x) (fun x _ => (closedBall_subset_ball
          (half_lt_self (pos x))).trans (he x))
  have p (x : X) :=
    iUnion₂_mono (s := fun i (_ : i ∈ J) => interior (K i)) (fun _ _ => interior_subset)
      (hJ (mem_range_self x))
  exact finiteCohomology_retract (fun x => (⟨f x, p x⟩ : (⋃ i ∈ J, K i))) (fun x => g x.val)
    (f.continuous.subtype_mk _) (continuousOn_iff_continuous_domRestrict.mp (hg.mono w)) l (finiteCohomology_union_convex J K (fun _ _ => isCompact_closedBall _ _) (fun _ _ => convex_closedBall ..)) -- p uses interior union subset.

end

end OAI.Topology.NeighborhoodRetract

/-! Use coordinates for the actual sheets, allowing a regular inequality. Relevant even for
using homological degree on side readings (because of the q shift for a surface in that
bigrading). -/

namespace OAI.Topology.NeighborhoodRetract

open Function Set _root_.Topology TopologicalSpace Filter Metric
open scoped Manifold _root_.Topology ContDiff
noncomputable section

open AlexanderSpanier OAI.Geometry.Skein OAI.Geometry.Manifold.PartialDiffeomorph

abbrev Plane := ℝ × ℝ

def halfPlane (w : Plane) := {v : Plane | w.2 ≤ v.2}

lemma isClosed_halfPlane (w : Plane) : IsClosed (halfPlane w) :=
  isClosed_le continuous_const continuous_snd

lemma tietze_halfBall (w : Plane) (r : ℝ) (h : 0 < r) :
    TietzeExtension.{0} (↑(closedBall w r ∩ halfPlane w)) := by
  let f : Plane → Plane := fun v => (v.1, max v.2 w.2)
  have hc : Continuous f := by fun_prop
  let K := closedBall w r
  let D := K ∩ halfPlane w
  have m : MapsTo f K D := fun x hx => by
    change (x.1, max x.2 w.2) ∈ K ∧ w.2 ≤ _
    refine ⟨?_, le_max_right ..⟩
    rcases le_total x.2 w.2 with a|a
    · rw [max_eq_right a]
      apply (show (max (dist x.1 w.1) (dist w.2 w.2)) ≤ r → _ from id)
      rw [max_le_iff, dist_self]; exact ⟨(max_le_iff.mp (show max _ _ ≤ r from hx)).1, h.le⟩
    rw [max_eq_left a]; exact hx
  have := Metric.instTietzeExtensionClosedBall.{0} ℝ w h
  apply TietzeExtension.of_retract (Z := K) ⟨inclusion (show D ⊆ K from inter_subset_left),
      (IsEmbedding.inclusion _).continuous⟩
    ⟨_, ((hc.comp continuous_subtype_val).subtype_mk (fun x : K => m x.prop))⟩
  ext x : 1
  apply Subtype.ext
  change f x.val = x.val
  dsimp only [f]; rw [max_eq_left]; exact x.prop.2

variable {X : Type} [TopologicalSpace X]
variable {A : Set X} {x : X} [T2Space X]

private lemma exists_chartNeighborhood (u : A) (c : OpenPartialHomeomorph X Plane)
    (hu : u.val ∈ c.source) (B : Set Plane)
    (h : ∀ᶠ x in 𝓝 u.val, x ∈ A ↔ c x ∈ B) (hb : IsClosed B)
    (e : ∀ r > (0 : ℝ), TietzeExtension.{0} (↑(closedBall (c u.val) r ∩ B))) :
    ∃ K ∈ 𝓝 u, IsClosed K ∧ TietzeExtension.{0} K ∧ ∃ f : C(K, (Fin 2 → ℝ)), Injective f := by
  let w := c u.val
  have he : {v | c.symm v ∈ A ↔ c (c.symm v) ∈ B} ∈ 𝓝 w := c.symm.continuousAt (c.map_source hu) (by
    rw [show c.symm w = u.val from c.left_inv hu]; exact h)
  obtain ⟨r, pos, k⟩ :=
    Metric.mem_nhds_iff.mp (inter_mem he (c.open_target.mem_nhds (c.map_source hu)))
  have k := (closedBall_subset_ball (half_lt_self pos)).trans k
  let L := closedBall w (r/2) ∩ B
  let T : Set X := c.symm '' L
  have sub : L ⊆ c.target := fun x hx => (k hx.1).2
  have inc : T ⊆ A := by
    rintro _ ⟨t, ht, rfl⟩
    exact (show _ ↔ _ from (k ht.1).1).mpr (by rw [c.right_inv (sub ht)]; exact ht.2)
  have hc : IsCompact T :=
    ((isCompact_closedBall w (r/2)).inter_right hb).image_of_continuousOn
      (c.symm.continuousOn.mono sub)
  let K : Set A := (↑) ⁻¹' T
  let E : K ≃ₜ L :=
    (inclusionHomeomorph inc).symm.trans (c.symm.homeomorphOfImageSubsetSource sub
        (t := T) rfl).symm
  let F : Plane ≃L[ℝ] (Fin 2 → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Plane, Module.finrank_prod])
  have : TietzeExtension.{0} (↑L) := e (r/2) (half_pos pos)
  refine ⟨K, ?_, hc.isClosed.preimage continuous_subtype_val, TietzeExtension.of_homeo E,
    ⟨F ∘ Subtype.val ∘ E, F.continuous.comp (continuous_subtype_val.comp E.continuous)⟩,
    F.injective.comp (Subtype.val_injective.comp E.injective)⟩
  filter_upwards [(continuous_subtype_val.continuousAt (x := u)).eventually h,
    (c.continuousAt hu).comp (continuous_subtype_val.continuousAt) (U := ball w (r/2)) (by
      exact ball_mem_nhds _ (half_pos pos)), continuous_subtype_val.continuousAt (c.open_source.mem_nhds hu)] with t ht hb hr
  exact (show t.val ∈ T from ⟨c t.val, ⟨ball_subset_closedBall hb, (show _ ↔ _ from ht).1 t.prop⟩,
        c.left_inv hr⟩)

variable [ChartedSpace (Euclidean 2) X] [IsManifold (𝓡 2) ∞ X]

def IsRegularAt (f : X → ℝ) (x : X) :=
    (∀ᶠ y in 𝓝 x, ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ f y) ∧ Surjective (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) f x)

def AdaptedAt (A : Set X) (x : X) := (A ∈ 𝓝 x) ∨ ∃ f : X → ℝ, IsRegularAt f x ∧
    ∀ᶠ y in 𝓝 x, y ∈ A ↔ f x ≤ f y

omit [T2Space X] [IsManifold (𝓡 2) ∞ X] in
lemma AdaptedAt.congr {B} (h : AdaptedAt A x) (e : ∀ᶠ y in 𝓝 x, y ∈ A ↔ y ∈ B) : AdaptedAt B x := by
  rcases h with h|⟨f,c,h⟩
  · exact Or.inl ((e.and h).mono fun _ hx => hx.1.mp hx.2)
  exact Or.inr ⟨f, c, (e.and h).mono fun _ hx => hx.1.symm.trans hx.2⟩

-- Choose a second function and use inverse theorem. Plane 2 tangent identification.
private theorem exists_adaptedCoordinates (L : Euclidean 2 →L[ℝ] ℝ) (h : Surjective L) :
    ∃ D : Euclidean 2 ≃L[ℝ] Plane, (ContinuousLinearMap.snd ℝ ℝ ℝ).comp D.toContinuousLinearMap =
      L := by
  obtain ⟨P, hP⟩ := L.ker_closedComplemented_of_finiteDimensional_range
  let A := P.equivProdOfSurjectiveOfIsCompl L (LinearMap.range_eq_of_proj hP)
    (LinearMap.range_eq_top.mpr h) (LinearMap.isCompl_of_proj hP).symm
  let E : L.ker ≃L[ℝ] ℝ := ContinuousLinearEquiv.ofFinrankEq (by
    have hF := A.toLinearEquiv.finrank_eq; rw [Module.finrank_prod] at hF; simp [Euclidean] at hF ⊢; omega)
  exact ⟨A.trans (E.prodCongr (ContinuousLinearEquiv.refl ℝ _)), rfl⟩

omit [T2Space X] in
lemma IsRegularAt.chart {f : X → ℝ} (h : IsRegularAt f x) :
    ∃ c : Geometry.Manifold.SmoothPartialEquiv (Euclidean 2) Plane X Plane, x ∈ c.source ∧
      EqOn f (Prod.snd ∘ c) c.source := by
  let a := ofChartAt (Euclidean 2) X x
  have hx : x ∈ a.source := mem_ofChartAt_source ..
  obtain ⟨D, hD⟩ := exists_adaptedCoordinates _ h.2
  let F := ContinuousLinearMap.fst ℝ ℝ ℝ
  let G := ContinuousLinearMap.snd ℝ ℝ ℝ
  let M := F.comp (D.toContinuousLinearMap.comp (a.tangentIso hx).symm.toContinuousLinearMap)
  let u (y : X) : Plane := (M (a y), f y)
  have ht : ∀ᶠ y in 𝓝 x, ContMDiffAt (𝓡 2) 𝓘(ℝ, Plane) ∞ u y := by
    filter_upwards [a.open_source.mem_nhds hx, h.1] with y hy hu
    exact (contMDiffAt_prod_module_iff u).mpr ⟨M.contMDiff.contMDiffAt.comp _ (a.contMDiffAt hy),
        hu⟩
  have he : mfderiv (𝓡 2) 𝓘(ℝ, Plane) u x = D.toContinuousLinearMap := by
    have pr (W : Plane →L[ℝ] ℝ) :
        mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (W ∘ u) x = W.comp (mfderiv (𝓡 2) 𝓘(ℝ, Plane) u x) := by
      rw [mfderiv_comp x ((W.contMDiff (n:=∞)).mdifferentiableAt (by simp))
          ((ht.self_of_nhds).mdifferentiableAt (by simp)),
        mfderiv_eq_fderiv, W.hasFDerivAt.fderiv]; rfl
    apply ContinuousLinearMap.ext; intro v; apply Prod.ext
    · have h' := pr F
      rw [show F ∘ u = M ∘ a from rfl, mfderiv_comp x (M.contMDiff.contMDiffAt.mdifferentiableAt
            (n:=∞) (by simp)) (a.mdifferentiableAt (by simp) hx), mfderiv_eq_fderiv,
          M.hasFDerivAt.fderiv] at h'
      exact (DFunLike.congr_fun h' v).symm.trans (congrArg (fun z => (D z).1)
          ((a.tangentIso hx).symm_apply_apply v))
    exact (DFunLike.congr_fun ((pr G).symm.trans hD.symm) v)
  obtain ⟨c, hc, hc'⟩ :=
    Geometry.Manifold.isLocalDiffeomorphAt_of_invertible_mfderiv ht ⟨D, he.symm⟩
  exact ⟨c, hc, fun x hx => congrArg Prod.snd (hc' hx)⟩

lemma hasExtensionCharts_of_adapted (h : ∀ x ∈ A, AdaptedAt A x) : HasExtensionCharts (↑A) 2 := by
  intro u
  rcases h u.val u.prop with hh|⟨f,p,e⟩
  · let D : Euclidean 2 ≃L[ℝ] Plane :=
      ContinuousLinearEquiv.ofFinrankEq (by simp [Euclidean, Plane, Module.finrank_prod])
    let c := (ofChartAt (Euclidean 2) X u.val).trans (ofLinearEquiv D)
    have he : u.val ∈ c.source := ⟨mem_ofChartAt_source .., by trivial⟩
    apply exists_chartNeighborhood u _ he univ _ isClosed_univ

    · intro r hr; rw [inter_univ]; exact Metric.instTietzeExtensionClosedBall ℝ _ hr
    · exact (show ∀ᶠ x in 𝓝 u.val, x ∈ A from hh).mono (fun x hx => iff_of_true hx (mem_univ _))
  obtain ⟨c, hc, t⟩ := p.chart
  apply exists_chartNeighborhood u c.toOpenPartialHomeomorph hc (halfPlane (c u.val)) _
    (isClosed_halfPlane _) (tietze_halfBall _)
  filter_upwards [c.open_source.mem_nhds hc, e] with y hy h
  change _ ↔ (c u.val).2 ≤ (c y).2
  rw [h, t hy, t hc]; rfl

end

end OAI.Topology.NeighborhoodRetract

/-! ## Regular inequality at a port or a cut -/

namespace OAI.Topology.NeighborhoodRetract

noncomputable section
open Function Set _root_.Topology TopologicalSpace Filter Metric
open scoped Manifold _root_.Topology ContDiff

open AlexanderSpanier OAI.Geometry.Skein OAI.Geometry.Skein.Cut
  OAI.Geometry.Manifold.PartialDiffeomorph

-- Since `Euclidean` d ≡ Euclidean.
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace AmbientSpace X]
  [ChartedSpace (Euclidean 3) Y]
  [IsManifold (𝓡 4) ∞ X] {s : FramedSubmanifold AmbientSpace X 2}
attribute [local instance] Cut.productCharts

section Chart
variable (c : Geometry.Manifold.SmoothPartialEquiv (ℝ × Euclidean 3) AmbientSpace (ℝ × Y) X)
  (x : s.support)

def collarHeight (y : s.support) : ℝ := (c.symm y.val).1

set_option backward.isDefEq.respectTransparency false in
lemma regularAt_collarHeight {y : ℝ × Y} (hy : y ∈ c.source) (hx : x.val = c y)
    (v : Euclidean 3) (hv : s.frame x.val (c.tangent y ((1 : ℝ), v)) = 0) :
      IsRegularAt (collarHeight (s := s) c) x := by
  have ht : x.val ∈ c.target := hx ▸ c.mem_target hy
  obtain ⟨z, hz⟩ := (s.frame_kernel x _).1 hv
  have f : ContMDiff 𝓘(ℝ, ℝ × Euclidean 3) 𝓘(ℝ, ℝ) ∞ (Prod.fst : ℝ × Y → ℝ) := by
    rw [modelWithCornersSelf_prod]; exact contMDiff_fst
  have rise (w : s.support) (he : w.val ∈ c.target) : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ × Euclidean 3) ∞
      (c.symm ∘ Subtype.val) w := (c.symm.contMDiffAt he).comp w (s.isEmbedding_inclusion.contMDiff w)
  have hi : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (collarHeight c : s.support → ℝ) x z = (show ℝ from 1) := by
    have hp (t : ℝ × Y) :
        mfderiv 𝓘(ℝ, ℝ × Euclidean 3) 𝓘(ℝ, ℝ) Prod.fst t = ContinuousLinearMap.fst ℝ ℝ _ := by
      rw [modelWithCornersSelf_prod]; exact mfderiv_fst
    have he := s.isEmbedding_inclusion.contMDiff x
    rw [show (collarHeight c : s.support → ℝ) = Prod.fst ∘ (c.symm ∘ Subtype.val) from rfl,
        mfderiv_comp x (f.mdifferentiableAt (by simp)) ((rise x ht).mdifferentiableAt (by simp)),
      mfderiv_comp x (c.symm.mdifferentiableAt (by simp) ht) (he.mdifferentiableAt (by simp)),hp]
    change (c.symm.tangent x.val (s.tangentInclusion x z)).1 = 1
    rw [hz, hx, show c.symm.tangent (c y) (c.tangent y (1, v)) =
        _ from (c.tangentIso hy).symm_apply_apply ((1 : ℝ), v)]
  constructor
  · filter_upwards [continuous_subtype_val.continuousAt (c.open_target.mem_nhds ht)] with w hw; exact f.contMDiffAt.comp w (rise w hw)
  intro w; let u : ℝ := w
  refine ⟨u • z, ?_⟩
  change (mfderiv _ _ _ x : Euclidean 2 →L[ℝ] ℝ) _ = u
  rw [map_smul, hi]; exact mul_one u

omit [IsManifold (𝓡 4) ∞ X] in
lemma regularAt_neg {x : s.support} {f : s.support → ℝ} (r : IsRegularAt f x) :
    IsRegularAt (fun u => -f u) x := by
  have d : ℝ →L[ℝ] ℝ := -ContinuousLinearMap.id ℝ ℝ

  refine ⟨r.1.mono fun _ h => h.neg, ?_⟩
  intro y; obtain ⟨v, hv⟩ := r.2 (-y)
  use v
  change (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (-f) x : Euclidean 2 →L[ℝ] ℝ) v = y
  rw [mfderiv_neg]; exact (congrArg (fun r : ℝ => -r) hv).trans (neg_neg (show ℝ from y))

end Chart

section
open OAI.Geometry.Skein.RadialCoordinates
variable (c : Geometry.Manifold.SmoothPartialEquiv AmbientSpace AmbientSpace AmbientSpace X)
  (hc : closedDisk 4 ⊆ c.source)
variable (x : s.support) (z : ThreeSphere) {L : FramedLink}

include hc
lemma regular_rim (hx : c (z.val) = x.val)
    (e : (s.frame (c z.val)).comp (c.tangent z.val) = L.cone.frame z.val) :
    IsRegularAt (collarHeight (RadialCoordinates.radial.trans c)) x := by
  let y : ℝ × ThreeSphere := (0, z)
  have yr : radial y = z.val := by simp [y]
  have hy : y ∈ (radial.trans c).source := ⟨by trivial, by change radial y ∈ c.source; rw [yr]; exact hc (Metric.sphere_subset_closedBall z.prop)⟩
  apply regularAt_collarHeight (radial.trans c) x hy (by simp [yr, hx]) 0
  let v : ℝ × Euclidean 3 := (1, 0)
  rw [← hx, (tangent_trans ..), yr, ContinuousLinearMap.comp_apply]
  refine (DFunLike.congr_fun e (radial.tangent y v)).trans ?_
  have hv := L.cone_frame 0 z v

  exact (show radial y = z.val from yr) ▸ hv.trans (map_zero _)

  exact hy

lemma adaptedAt_ball (hz : c z.val = x.val) (l : ∀ w ∈ unitSphere 4,
      (s.frame (c w)).comp (c.tangent w) = L.cone.frame w) :
    AdaptedAt (Subtype.val ⁻¹' (c '' disk 4)ᶜ) x ∧ AdaptedAt (Subtype.val ⁻¹' (c '' closedDisk 4))
      x := by
  let D := RadialCoordinates.radial.trans c
  have e := regular_rim c hc x z hz (l z.val z.prop)
  have he (y : s.support) (hy : y.val ∈ D.target) : y.val = c (radial (D.symm y.val)) :=
    (D.apply_symm_apply hy).symm
  have k (y : s.support) : ‖radial (D.symm y.val)‖ = Real.exp (collarHeight D y) := by
    have e (p : ℝ × ThreeSphere) : ‖radial p‖ = Real.exp p.1 := by
      rcases p with ⟨p, z⟩; simp [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact e _
  have hx : D (0,z) = x.val := by simp [D,hz]
  have hr : ((0:ℝ),z)∈ D.source := ⟨by trivial,by
    change radial (0, z) ∈ c.source
    rw [radial_apply, Real.exp_zero, one_smul]
    exact hc (Metric.sphere_subset_closedBall z.prop)⟩
  have hm := (show x.val ∈ D.target from hx ▸ D.mem_target hr)
  have hnear : ∀ᶠ y : s.support in 𝓝 x, y.val ∈ D.target :=
    continuous_subtype_val.continuousAt (D.open_target.mem_nhds hm)
  have read : collarHeight D x = 0 := by rw [collarHeight,← hx,D.symm_apply_apply hr]
  have test {U : Set AmbientSpace} (hw : U ⊆ c.source) : ∀ᶠ y : s.support in 𝓝 x,
      y.val ∈ c '' U ↔ radial (D.symm y.val) ∈ U := hnear.mono fun y hy => by
    have r := he y hy; refine ⟨?_, fun w => ⟨_, w, r.symm⟩⟩
    rintro ⟨v, w, hv⟩; exact (show v = radial (D.symm y.val) from c.injOn_source (hw w) (D.mem_source hy).2 (hv.trans r)) ▸ w
  constructor
  · apply Or.inr; use collarHeight D, e; filter_upwards [test ((ball_subset_closedBall).trans hc)] with y hy
    rw [read, mem_preimage, mem_compl_iff, hy]; simp only [mem_ball, dist_zero_right, k, Real.exp_lt_one_iff, not_lt]
  apply Or.inr; refine ⟨_, regularAt_neg (show IsRegularAt (collarHeight D) x from e), ?_⟩; filter_upwards [test hc] with y hy
  rw [read, mem_preimage, hy, neg_le_neg_iff]; simp only [closedDisk, mem_closedBall, dist_zero_right, k, Real.exp_le_one_iff]

end

variable {o : Geometry.Manifold.ChartOrientation AmbientSpace X} {I : Type} (p : I → EmbeddedBall o)
  (l : I → FramedLink)
  (k : ∀ i z, z ∈ unitSphere 4 → (s.frame ((p i).chart z)).comp ((p i).chart.tangent z) =
      (l i).cone.frame z)
  (a : Pairwise (Disjoint on (fun i => (p i).body)))
  {A B : Set X}
open scoped Function

variable [T2Space X]

include k a in
lemma adaptedAt_puncture (h : ∀ i, (p i).body ⊆ interior A) [Finite I] (x : s.support)
    (hx : x.val ∈ A \ ⋃ i, (p i).inside) (ha : x.val ∉ ⋃ i, (p i).body →
        AdaptedAt (Subtype.val ⁻¹' A) x) :
    AdaptedAt (Subtype.val ⁻¹' (A \ ⋃ i, (p i).inside)) x := by
  classical
  by_cases hu : x.val ∈ ⋃ i, (p i).body
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hu; obtain ⟨z, w, e⟩ := ((p i).body_eq ▸ hi : x.val ∈ (p i).inside ∪ (p i).boundary).resolve_left
      (fun u => hx.2 (mem_iUnion.mpr ⟨i, u⟩))
    have hy := (adaptedAt_ball (p i).chart (p i).disk_subset_source x ⟨z, w⟩ e (k i)).1
    apply hy.congr
    have he (j : I) : ∀ᶠ y : s.support in 𝓝 x, j ≠ i → y.val ∉ (p j).inside := by
      by_cases e : i = j
      · exact Eventually.of_forall fun _ z => (z e.symm).elim
      filter_upwards [continuous_subtype_val.continuousAt ((p j).body_closed.isOpen_compl.mem_nhds
        (show x.val ∉ (p j).body from Set.disjoint_left.mp (a e) hi))] with t ht using fun _ hz => ht ((p j).inside_sub hz)
    filter_upwards [continuous_subtype_val.continuousAt (mem_interior_iff_mem_nhds.mp (h _ hi)),
        eventually_all.mpr he] with y hy ht
    change y.val ∉ (p i).inside ↔ _ ∧ _
    refine ⟨fun e => ⟨hy, fun w => ?_⟩, fun u t => u.2 (mem_iUnion.mpr ⟨i, t⟩)⟩
    obtain ⟨j, u⟩ := mem_iUnion.mp w; by_cases v : j = i
    · exact e (v ▸ u)
    exact ht j v u
  apply (ha hu).congr; filter_upwards [continuous_subtype_val.continuousAt ((isClosed_iUnion_of_finite
    (fun i => (p i).body_closed)).isOpen_compl.mem_nhds hu)] with t ht
  exact ⟨fun h => ⟨h, fun hz => ht (iUnion_mono (fun i => (p i).inside_sub) hz)⟩, fun h => h.1⟩

omit [T2Space X] in -- Still via metrizable.
omit [IsManifold (𝓡 4) ∞ X] in
lemma finiteCohomology_surface [MetrizableSpace X] (ha : A ⊆ s.support) (c : IsCompact A)
    (he : ∀ x ∈ (Subtype.val ⁻¹' A : Set s.support), AdaptedAt (Subtype.val ⁻¹' A :
          Set s.support) x) :
    FiniteCohomology A := by
  let E := inclusionHomeomorph ha
  have : CompactSpace A := isCompact_iff_compactSpace.mp c
  have := E.compactSpace
  exact (hasEuler_homeomorph (e := E.symm) ⟨finiteCohomology_of_extensionCharts
        (hasExtensionCharts_of_adapted he), rfl⟩).1

end

end OAI.Topology.NeighborhoodRetract
