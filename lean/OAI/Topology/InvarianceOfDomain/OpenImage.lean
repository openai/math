import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Topology.Compactification.OnePoint.Sphere
import OAI.Topology.Cell.Basic
import OAI.Topology.HomologySphere.HomotopyEquivalence
import OAI.Topology.InvarianceOfDomain.HemisphereCycles

/-!
The odd-degree argument for antipodal maps yields invariance of domain for equal-dimensional
charts. We apply it to the one-point compactification and the removal of chart balls.
-/

namespace OAI.Topology.InvarianceOfDomain

open Function Set _root_.Topology TopologicalSpace Filter Metric ContinuousMap
open OAI.AlgebraicTopology.SingularHomology OAI.AlgebraicTopology.NatChainComplex
  OAI.AlgebraicTopology.NatChainComplex.Subcomplex OAI.AlgebraicTopology.SingularHomology.Spheres

noncomputable section
variable {n : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {E : Type*} [AddGroup E] [TopologicalSpace E] [ContinuousNeg E]

def antipodal (E : Type*) [AddGroup E] [TopologicalSpace E] [ContinuousNeg E] :
    Involution (PuncturedSpace (0 : E)) := {
  op := {
    toFun x := ⟨-x.val, fun i => x.2 (neg_eq_zero.mp i)⟩
    continuous_toFun := by fun_prop }
  involutive x := Subtype.ext (neg_neg x.val) }

private theorem antipodal_zero_dim : (antipodal (Spheres.CoordSpace 0)).HasGenerator 0 := by
  let _ : IsEmpty (PuncturedSpace (0 : Spheres.CoordSpace 0)) :=
    ⟨fun y => y.2 (Subsingleton.elim (y.val) 0)⟩
  refine ⟨basisChain default, rfl, fun ⟨u, h⟩ => ?_⟩
  rw [empty_chain_eq_zero u, map_zero] at h
  exact (one_ne_zero (α := ModTwo)) (by
    simpa [basisChain, AlgebraicTopology.AugmentedSemisimplicialSet.generator,
        AlgebraicTopology.AugmentedSemisimplicialSet.Ch] using (congrArg
      (fun f : Simplex (PuncturedSpace (0 : Spheres.CoordSpace 0)) 0 →₀ ModTwo => f default) h.symm))

private def equatorMap (n) :
    C(PuncturedSpace (0 : Spheres.CoordSpace n), ℝ×PuncturedSpace (0 : Spheres.CoordSpace n)) :=
  (ContinuousMap.const _ 0).prodMk (ContinuousMap.id _)

private theorem antipodal_succ (p : (antipodal (Spheres.CoordSpace n)).HasGenerator n) :
    (antipodal (ℝ × Spheres.CoordSpace n)).HasGenerator (n+1) := by
  let d := antipodal (ℝ × Spheres.CoordSpace n)
  let h := PuncturedProduct.interHomeomorph (0 : Spheres.CoordSpace n)
  let t := h.symm.toHomotopyEquiv.toFun.comp (equatorMap n)
  refine Involution.suspend_generator d _ (PuncturedProduct.side_cover _) ?_ ?_ t ?_ ?_ p
  · rintro x (a|b)
    · change 0 < (-1 : ℝ)* -x.val.1 ∨ -x.val.2 ≠ _
      exact Or.inl (by simpa using a)
    change 0 < (-1 : ℝ)* -x.val.1 ∨ -x.val.2 ≠ _
    exact Or.inr (neg_ne_zero.mpr b)
  · exact (Hom.exactAt_iff _ (quasiIso_of_homotopyEquiv (PuncturedProduct.sideHomotopyEquiv
            (0 : Spheres.CoordSpace n) (e := 1) (by norm_num)) n)).mpr Spheres.contractible_exactAt
  · let r := ContinuousMap.snd (α := ℝ) (β := PuncturedSpace (0 : Spheres.CoordSpace n))
    unfold t; rw [← pushforward_comp, Hom.homologyMap_comp, LinearMap.coe_comp]
    refine Injective.comp (quasiIso_of_homotopyEquiv h.symm.toHomotopyEquiv n).1
      (LeftInverse.injective (g := ⇑((pushforward r (k := ModTwo)).homologyMap n)) fun x => LinearMap.congr_fun (show (pushforward r (k := ModTwo)).homologyMap n ∘ₗ (pushforward (equatorMap n)).homologyMap n = LinearMap.id from by rw [← Hom.homologyMap_comp, pushforward_comp, show r.comp (equatorMap n) = ContinuousMap.id _ from rfl, pushforward_id, Hom.homologyMap_id]) x)
  intro x; apply Subtype.ext
  refine Prod.ext ?_ rfl; exact neg_zero

set_option maxHeartbeats 400000 in
private theorem antipodal_hasGenerator (n) : (antipodal (Spheres.CoordSpace n)).HasGenerator n := by
  induction n with
  | zero => exact antipodal_zero_dim
  | succ n ih =>
    let h :=
      Spheres.punctureHomeomorph (Spheres.splitCoord (n := n)).symm
        (x := (0 : ℝ× Spheres.CoordSpace n))
      (y := 0) ((Spheres.splitCoord (n := n)).symm_apply_eq.mpr Spheres.splitCoord_zero)
    obtain ⟨t, u, v⟩ := antipodal_succ ih
    let g := h.toHomotopyEquiv
    have k : ∀ x, g.toFun ((antipodal _).op x) = (antipodal _).op (g.toFun x) := by
      intro x; apply Subtype.ext; funext i; refine Fin.cases ?_ (fun i => ?_) i
      · rfl
      change @Fin.cons n (fun _ => ℝ) (-x.val.1) (-x.val.2) i.succ =
        -(@Fin.cons n (fun _ => ℝ) x.val.1 x.val.2 i.succ)
      simp
    exact ⟨_, Involution.map_hemisphere _ _ g.toFun k _ u, fun F' => v (
      (pushforward g.toFun).injective_iff.mp (quasiIso_of_homotopyEquiv g _).1 _ ((antipodal _).cycle t u) F')⟩

theorem odd_degree (f : C(PuncturedSpace (0 : Spheres.CoordSpace n),
        PuncturedSpace (0 : Spheres.CoordSpace n))) (f0 : ∀ x,
    f ((antipodal _).op x)=(antipodal _).op (f x)) : ∃ t : ReducedGroup ModTwo (PuncturedSpace (0:Spheres.CoordSpace n)) n, (pushforward f).homologyMap n t ≠ 0 := by
  obtain ⟨x, r, w⟩ := antipodal_hasGenerator n; let p := antipodal (Spheres.CoordSpace n)
  let t := cl x (p.cycle x r)
  refine ⟨t, fun h => w ((cl_zero (p.cycle x r)).mp ?_)⟩
  rw [p.hemisphere_class_eq Spheres.punctured_origin _ _ r (p.map_hemisphere p f f0 _ r)]; exact h

end

end OAI.Topology.InvarianceOfDomain

namespace OAI.Topology.InvarianceOfDomain

open Function Set _root_.Topology TopologicalSpace Filter Metric ContinuousMap
open OAI.AlgebraicTopology.SingularHomology OAI.AlgebraicTopology.NatChainComplex
  OAI.AlgebraicTopology.NatChainComplex.Subcomplex OAI.AlgebraicTopology.SingularHomology.Spheres
open scoped unitInterval

noncomputable section
variable {n : ℕ}

private def slice {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(I × X, Y))
    (t : I) :
    C(X, Y) :=
  ⟨fun x => f (t, x), by fun_prop⟩

private theorem homotopic_slices {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(I × X, Y)) :
    Homotopic (InvarianceOfDomain.slice f 0) (InvarianceOfDomain.slice f 1) :=
      ⟨ ⟨f, fun _ => rfl, fun _ => rfl⟩ ⟩

local notation "E"=> Spheres.CoordSpace n
local notation "Y"=> PuncturedSpace (0:E)
attribute [local instance] Classical.propDecidable

set_option maxHeartbeats 400000 in
/-- The image of a closed ball contains a neighborhood of the image of its center. -/
private theorem image_closedBall_mem_nhds (f : E → E) (x : E) (r : ℝ) (e : 0 < r)
    (c : ContinuousOn f (closedBall x r))
    (u : InjOn f (closedBall x r)) : f '' closedBall x r ∈ 𝓝 (f x) := by
  let C := closedBall x r; let K := Metric.sphere x r
  have o : f x ∉ f '' K := by
    rintro ⟨y, t, v⟩; rw [u (sphere_subset_closedBall t) (mem_closedBall_self e.le) v] at t
    exact (ne_of_gt e) (by simpa using Eq.symm (mem_sphere.mp t))
  obtain ⟨s, w, i⟩ := Metric.mem_nhds_iff.mp ((((isCompact_sphere x r).image_of_continuousOn
    (c.mono sphere_subset_closedBall)).isClosed).compl_mem_nhds o)
  refine mem_of_superset (ball_mem_nhds _ w) (fun y l => ?_)
  by_contra a
  let z (y : Y) := (r/‖y.val‖) • y.val
  have h (y : Y) : ‖z y‖ = r := by
    have t := norm_pos_iff.mpr (show y.val ≠ 0 from y.prop)
    exact (norm_smul_of_nonneg (div_nonneg e.le t.le) y.val).trans (div_mul_cancel₀ _ t.ne')
  have v : Continuous z := (continuous_const.div₀ (continuous_norm.comp continuous_subtype_val)
    (fun u : Y => norm_ne_zero_iff.mpr u.prop)).smul continuous_subtype_val
  let f0 (y : Y) := x+z y
  have Z (y) : f0 y∈ K := by rw [mem_sphere,dist_eq_norm]; simp [f0,h]
  let A (t : I) (y : Y) := x - (t : ℝ) • z y
  have B (t : I) y : dist (A t y) x = t.val*r := by
    rw [dist_eq_norm, show A t y-x = -(t.val • z y) by unfold A; abel, norm_neg, norm_smul_of_nonneg t.prop.1, h]
  have D (t y) : A t y ∈ C := by apply le_trans (B t y).le; simpa using mul_le_mul_of_nonneg_right t.prop.2 e.le
  have U : Continuous (f ∘ f0) :=
    c.comp_continuous (continuous_const.add v) fun y => sphere_subset_closedBall (Z y)
  let F1 : C(I × Y, Y) := {
    toFun q := ⟨f (f0 q.2)- f (A q.1 q.2), fun x_ => ?nn⟩
    continuous_toFun := ((U.comp continuous_snd).sub (c.comp_continuous (show
       Continuous (fun q : I × Y=> A q.1 q.2) from by unfold A; fun_prop) (fun y=> D ..))).subtype_mk _ }
  case nn =>
    have m := sub_eq_zero.mp (mem_singleton_iff.mp x_)
    have k := u (sphere_subset_closedBall (Z q.2)) (D ..) m
    replace k : (1+(q.1 : ℝ)) • z q.2 = 0 := by
      apply add_left_cancel (a := x); rw [add_smul, one_smul, ← add_assoc]; change x+_ = _ at k; rw [k]; simp [A]

    exact (norm_ne_zero_iff.mp (by rw [h]; exact e.ne')) ((smul_eq_zero.mp k).resolve_left (add_pos_of_pos_of_nonneg zero_lt_one q.1.prop.1).ne')
  have other (x : Y) : z ((antipodal _).op x) = - z x := by change (r/‖-x.val‖) • (-x.val) = _; rw [norm_neg, smul_neg]
  obtain ⟨H, hH⟩ := odd_degree (InvarianceOfDomain.slice F1 1) (fun t => by
    apply Subtype.ext; change f (x+_) - f (x-(1 : I).val•_) = -(f (x+z t)- f (x-(1 : I).val • _)); rw [other]; simp; rw [← sub_eq_add_neg])
  let point (t : I) := t.val • (y-f x) + f x
  have inside (t : I) : point t ∈ ball (f x) s := by
    unfold point; rw [mem_ball, dist_eq_norm, add_sub_cancel_right, norm_smul_of_nonneg t.prop.1, ← dist_eq_norm];
    apply lt_of_le_of_lt _ (mem_ball.mp l)
    simpa using mul_le_mul_of_nonneg_right t.prop.2 (show 0 ≤ dist y (f x) from dist_nonneg)
  let G : C(I × Y, Y) := {
    toFun q := ⟨f (f0 q.2)-point q.1, fun t => i (inside q.1) ⟨f0 q.2, Z q.2, sub_eq_zero.mp t⟩⟩
    continuous_toFun := ((U.comp continuous_snd).sub (show Continuous (fun q : I × Y=> point q.1) from by unfold point; fun_prop)).subtype_mk _ }
  let T : C(Y, C) :=
    ⟨fun y => ⟨f0 y, sphere_subset_closedBall (Z y)⟩, (continuous_const.add v).subtype_mk _⟩
  let R : C(↥C, Y) := {
    toFun q := ⟨f q.val-y, fun t => a ⟨q.val, q.prop, sub_eq_zero.mp t⟩⟩
    continuous_toFun := ((continuousOn_iff_continuous_domRestrict.mp c).sub continuous_const).subtype_mk _ }
  have k :
      (pushforward (InvarianceOfDomain.slice F1 1)).homologyMap (k := ModTwo) n =
        (pushforward R).homologyMap n ∘ₗ (pushforward T).homologyMap n := by
    rw [← homologyMap_eq_of_homotopic (homotopic_slices F1), show InvarianceOfDomain.slice F1 0 =
        InvarianceOfDomain.slice G 0 from ContinuousMap.ext (fun t => ?_),
        homologyMap_eq_of_homotopic (homotopic_slices G),
      ← Hom.homologyMap_comp, pushforward_comp, show InvarianceOfDomain.slice G 1 = R.comp T from ContinuousMap.ext (fun t => ?_)]
    · apply Subtype.ext; change f _-point 1 = f (f0 t)-y; congr; simp [point]
    · apply Subtype.ext; change f _-f (A 0 t) = f (f0 t)-point 0; simp [A, point]
  let _ : ContractibleSpace ↥C := (convex_closedBall x r).contractibleSpace
    ⟨x, mem_closedBall_self e.le⟩
  apply hH; rw [k, LinearMap.comp_apply, exactAt_iff_eq_zero.mp Spheres.contractible_exactAt ((pushforward T).homologyMap n H), map_zero]

variable {X J : Type*} [NormedAddCommGroup X] [NormedAddCommGroup J]
  [NormedSpace ℝ X] [NormedSpace ℝ J] [FiniteDimensional ℝ X] [FiniteDimensional ℝ J]

/-- A continuous injection on an open set in equal-dimensional normed spaces has open image. -/
theorem isOpen_image_of_eq_dim (d : Module.finrank ℝ X = Module.finrank ℝ J) {W : Set X} {f : X→ J}
    (h : ContinuousOn f W) (i : InjOn f W)
    (o : IsOpen W) : IsOpen (f '' W) := by
  let n := Module.finrank ℝ X
  let U :=
    (ContinuousLinearEquiv.ofFinrankEq (show Module.finrank ℝ X = Module.finrank ℝ
          (Spheres.CoordSpace n)
    from by simp [Spheres.CoordSpace,n])).toHomeomorph
  let V :=
    (ContinuousLinearEquiv.ofFinrankEq (show Module.finrank ℝ J = Module.finrank ℝ
          (Spheres.CoordSpace n)
    from by simp [Spheres.CoordSpace,n,d])).toHomeomorph
  rw [← V.isOpen_image, isOpen_iff_mem_nhds]; rintro _ ⟨_, ⟨x, t, rfl⟩, rfl⟩
  let A := U.symm ⁻¹' W
  have v : A ∈ 𝓝 (U x) := ((o.preimage U.symm.continuous).mem_nhds (by simpa using t))
  obtain ⟨ε, e, b⟩ := Metric.mem_nhds_iff.mp v
  have c := (closedBall_subset_ball (half_lt_self e)).trans b
  let g := ⇑V ∘ f ∘ ⇑U.symm
  have k := image_closedBall_mem_nhds g (U x) (ε/2) (half_pos e) (V.continuous.comp_continuousOn
    (h.comp U.symm.continuous.continuousOn c)) (V.injective.injOn.comp
    (i.comp U.symm.injective.injOn c) (Set.mapsTo_univ ..))
  rw [show V (f x) = g (U x) by simp [g]]
  exact mem_of_superset k (image_subset_iff.mpr fun y m => mem_image_of_mem _
      (mem_image_of_mem _ (c m)))

end

end OAI.Topology.InvarianceOfDomain

namespace OAI.Topology.InvarianceOfDomain

open Set Function _root_.Topology TopologicalSpace Filter Metric

noncomputable section
variable {n : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Set X} {B : Set Y}

def ManifoldPoint (n : ℕ) (x : X) := ∃ f : Cell.ModelSpace n → X, IsOpenEmbedding f ∧ x ∈ range f

theorem ManifoldPoint.transport (f : X → Y) (h : IsOpenEmbedding f) {x : X}
    (c : ManifoldPoint n x) :
    ManifoldPoint n (f x) := by
  obtain ⟨g, t, v, rfl⟩ := c; exact ⟨_, h.comp t, v, rfl⟩

theorem ManifoldPoint.of_model {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {f : E→X} (d : Module.finrank ℝ E = n) (h : IsOpenEmbedding f) (x : E) :
      ManifoldPoint n (f x) := by
  let v :=
    (ContinuousLinearEquiv.ofFinrankEq (show Module.finrank ℝ (Cell.ModelSpace n) =
          Module.finrank ℝ E from by simp [Cell.ModelSpace, d])).toHomeomorph
  exact ⟨_, h.comp v.isOpenEmbedding, v.symm x, congrArg f (v.apply_symm_apply x)⟩

private lemma image_mem_nhds_model {f : X → Y} (x : X) (c : ManifoldPoint n x)
    (d : ManifoldPoint n (f x))
    (h : ContinuousOn f A) (u : InjOn f A) (k : IsOpen A) (t : x ∈ A) : f '' A ∈ 𝓝 (f x) := by
  classical
  obtain ⟨g, b, v, rfl⟩ := c
  obtain ⟨e, w, m⟩ := d
  -- g⁻¹ chart, f, e⁻¹ chart near v.
  let U := A ∩ f ⁻¹' (range e)
  let p := g ⁻¹' U
  have M : v ∈ p := ⟨t, m⟩
  let i : range e → Cell.ModelSpace n := w.toIsEmbedding.toHomeomorph.symm
  let j (y : Cell.ModelSpace n) := if h : f (g y) ∈ range e then i ⟨_, h⟩ else 0
  have W : ContinuousOn j p := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    let k : p→ range e := fun y => ⟨f (g y.val), y.prop.2⟩
    have c : Continuous k := Continuous.subtype_mk
      ((continuousOn_iff_continuous_domRestrict.mp ((h.mono inter_subset_left).comp b.continuous.continuousOn
        (mapsTo_preimage g U)) )) _
    refine (w.toIsEmbedding.toHomeomorph.symm.continuous.comp c).congr ?_; intro y
    dsimp [j, Set.domRestrict]; rw [dite_eq_left (show f (g y.val) ∈ range e from y.prop.2)]
  have l (x) (v : x ∈ p) : e (j x) = f (g x) := by
    unfold j; rw [dite_eq_left (show f (g x) ∈ range e from v.2)]; exact congrArg Subtype.val
      (w.toIsEmbedding.toHomeomorph.apply_symm_apply _)
  have K := isOpen_image_of_eq_dim (W := p) rfl W (fun x h y b' e' => b.injective (u h.1 b'.1
    (((l x h).symm.trans (congrArg _ e')).trans (l y b')))) ((h.isOpen_inter_preimage k w.isOpen_range).preimage b.continuous)
  rw [← l v M]; exact mem_of_superset ((w.isOpenMap _ K).mem_nhds
    (mem_image_of_mem _ (mem_image_of_mem j M))) (by rintro _ ⟨_,⟨x,v,rfl⟩,rfl⟩; exact ⟨g x,v.1,(l _ v).symm⟩)

theorem image_mem_nhds {f : X → Y} {x : X} (c : ManifoldPoint n x) (d : ManifoldPoint n (f x))
    (h : ContinuousOn f A)
    (u : InjOn f A) (a : A∈𝓝 x) : f '' A ∈ 𝓝 (f x) :=
  mem_of_superset (image_mem_nhds_model _ c d (h.mono interior_subset)
      (u.mono interior_subset) isOpen_interior
    (mem_interior_iff_mem_nhds.mpr a)) (image_mono interior_subset)

theorem mem_interior_of_chart [T2Space X] [T2Space Y] {x : X} {y : Y} (c : ManifoldPoint n x)
    (d : ManifoldPoint n y)
    (b : CompactGraph A B) (z : b.rel x y) (e : x ∈ interior A) : y ∈ interior B := by
  classical
  let f (v : X) := if h : v ∈ A then (b.map ⟨v, h⟩).val else y
  have F (v) (h : v ∈ A) : f v = (b.map ⟨v, h⟩).val := dite_eq_left h
  have h : ContinuousOn f A := continuousOn_iff_continuous_domRestrict.mpr
    ((continuous_subtype_val.comp b.map.continuous).congr (fun v => (F v v.prop).symm))
  have t : f x = y := (F x (b.mem_dom z)).trans (b.map_eq z)
  apply mem_interior_iff_mem_nhds.mpr
  rw [← t]
  refine mem_of_superset (image_mem_nhds c (t.symm ▸ d) h ?_ (mem_interior_iff_mem_nhds.mp e)) ?_
  · intro x u y v k
    exact congrArg Subtype.val (b.map.injective (Subtype.ext (((F x u).symm.trans k).trans
            (F y v))))
  rintro _ ⟨y, h, rfl⟩
  rw [F y h]; exact (b.map _).prop

theorem ManifoldPoint.prod {m : ℕ} {x : X} {y : Y} (u : ManifoldPoint m x)
    (v : ManifoldPoint n y) : ManifoldPoint (m + n) (x, y) := by
  rcases u with ⟨f, a, t, rfl⟩
  rcases v with ⟨g, b, s, rfl⟩
  exact ManifoldPoint.of_model (by simp [Cell.ModelSpace]) (a.prodMap b) (t, s)

theorem ManifoldPoint.of_finrank {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (dim : Module.finrank ℝ E = n) (x : E) : ManifoldPoint n x :=
  ManifoldPoint.of_model dim .id _

theorem ManifoldPoint.isOpen_image (u : ∀ x : X, ManifoldPoint n x)
    (v : ∀ y : Y, ManifoldPoint n y) {K : Set X} {f : X → Y} (h : ContinuousOn f K)
    (j : InjOn f K) (l : A ⊆ K) (o : IsOpen A) : IsOpen (f '' A) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro _ ⟨x, i, rfl⟩
  exact image_mem_nhds (u _) (v _) (h.mono l) (j.mono l) (o.mem_nhds i)

theorem ManifoldPoint.interior_image [T2Space X] [T2Space Y]
    (u : ∀ x : X, ManifoldPoint n x) (v : ∀ y : Y, ManifoldPoint n y)
    {K : Set X} {f : X → Y} (c : IsCompact K) (h : ContinuousOn f K) (j : InjOn f K) :
    interior (f '' K) = f '' interior K := by
  let p := CompactGraph.ofContinuousOn c f h rfl j
  apply Subset.antisymm _
    (interior_maximal (image_mono interior_subset)
      (ManifoldPoint.isOpen_image u v h j interior_subset isOpen_interior))
  intro y t
  obtain ⟨x, w⟩ := p.ran.mpr (interior_subset t)
  exact ⟨x, mem_interior_of_chart (v _) (u _) p.symm w t, (CompactGraph.ofContinuousOn_rel.mp w).2⟩

end

end OAI.Topology.InvarianceOfDomain

namespace OAI.Topology.InvarianceOfDomain.OnePointInversion

open Function Set _root_.Topology TopologicalSpace Metric Filter Bornology
open scoped OnePoint

noncomputable section
variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

attribute [local instance] Classical.propDecidable
private def inversion (x : E) := ‖x‖⁻¹ • ‖x‖⁻¹ • x

omit [FiniteDimensional ℝ E] in
private theorem norm_inversion (x : E) : ‖inversion x‖ = ‖x‖⁻¹ := by
  rcases eq_or_ne x 0 with rfl|e; simp [inversion]
  have k : 0 ≤ ‖x‖⁻¹ := by positivity
  rw [inversion, norm_smul_of_nonneg k, norm_smul_of_nonneg k, inv_mul_cancel₀
      (norm_ne_zero_iff.mpr e), mul_one]

private def extendedInv (x : OnePoint E) : OnePoint E := OnePoint.rec (↑(0 : E))
    (fun x => if x = (0 : E) then ∞ else ↑(inversion x)) x

omit [FiniteDimensional ℝ E] in
private lemma extendedInv_coe (x : E) :
    extendedInv (E := E) ↑x = if x = 0 then ∞ else ↑(inversion x) := rfl

omit [FiniteDimensional ℝ E] in
private theorem involutive : Involutive (extendedInv : OnePoint E → OnePoint E) := by
  refine OnePoint.forall.mpr ⟨?_, fun x => ?_⟩
  · change extendedInv (E := E) ↑(0 : E)=∞; rw [extendedInv_coe, ite_eq_left rfl]
  rw [extendedInv_coe]; by_cases e : x = 0
  · subst x; rw [ite_eq_left rfl]; rfl
  have d := norm_ne_zero_iff.mpr e
  rw [ite_eq_right e, extendedInv_coe, ite_eq_right (norm_ne_zero_iff.mp
        ((norm_inversion x).symm ▸ inv_ne_zero d))]
  exact congrArg (OnePoint.some) (by
    dsimp only [inversion]; simp_rw [(show ‖‖x‖⁻¹ • _‖ = ‖x‖⁻¹ from norm_inversion x)]
    rw [inv_inv, smul_inv_smul₀ d, smul_inv_smul₀ d])

private theorem continuous_extendedInv : Continuous (extendedInv : OnePoint E → OnePoint E) := by
  apply (OnePoint.continuous_iff _).mpr; constructor
  · rw [coclosedCompact_eq_cocompact]
    refine tendsto_def.mpr (fun s v => ?_)
    obtain ⟨ε, i, t⟩ :=
      Metric.mem_nhds_iff.mp (OnePoint.continuous_coe.continuousAt.preimage_mem_nhds
          (x := (0 : E)) v)
    filter_upwards [ (isCompact_closedBall (0 : E) ε⁻¹).compl_mem_cocompact ] with x t0
    have h : ε⁻¹ < ‖x‖ := lt_of_not_ge (mt mem_closedBall_zero_iff.mpr t0)
    rw [mem_preimage, extendedInv_coe, ite_eq_right (norm_pos_iff.mp ((inv_pos.mpr i).trans h))]
    exact t (mem_ball_zero_iff.mpr (by rw [norm_inversion]; simpa using inv_strictAnti₀ (inv_pos.mpr i) h))
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases h : x = 0
  · subst x; rw [ContinuousAt, extendedInv_coe, ite_eq_left rfl, OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
    rintro C ⟨v, c⟩
    obtain ⟨R, w⟩ := c.isBounded.exists_norm_le
    let δ := max R 1
    have i : 0 < δ := zero_lt_one.trans_le (le_max_right ..)
    filter_upwards [ball_mem_nhds (0 : E) (inv_pos.mpr i)] with x t
    rw [extendedInv_coe]
    split_ifs with k; exact Or.inr rfl
    refine Or.inl (mem_image_of_mem (fun x : E => (↑x : OnePoint E)) (show inversion x ∉
          C from fun h => ?_))
    apply not_lt_of_ge ((w _ h).trans (le_max_left R 1))
    rw [norm_inversion]; simpa only [inv_inv] using inv_strictAnti₀ (norm_pos_iff.mpr k) (mem_ball_zero_iff.mp t)
  apply (OnePoint.continuous_coe.continuousAt.comp (show ContinuousAt inversion x from by
    unfold inversion; fun_prop (disch := exact norm_ne_zero_iff.mpr h))).congr
  filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds (show x ∉ {(0 : E)} from h)] with x h
  symm; rw [extendedInv_coe, ite_eq_right (show x ≠ 0 from h)]
  rfl

/-- Inversion exchanges the origin and infinity in the one-point compactification. -/
def inversionHomeo (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    OnePoint E ≃ₜ OnePoint E :=
 ⟨⟨extendedInv, extendedInv, involutive, involutive⟩, continuous_extendedInv,
     continuous_extendedInv⟩

abbrev point (x : E) := OnePoint.some x

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
@[simp] theorem point_mem {s : Set E} (x : E) : point x ∈ point '' s ↔ x ∈ s :=
  OnePoint.coe_injective.mem_set_image

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
@[simp] theorem infty_notMem_image {s : Set E} : ∞ ∉ point '' s := OnePoint.infty_notMem_image_coe

@[simp] theorem map_infty : inversionHomeo E ∞ = point 0 := rfl

@[simp] theorem map_zero : inversionHomeo E (point 0)=∞ := involutive (∞:OnePoint E)

@[simp] theorem map_map (x : OnePoint E) : inversionHomeo E (inversionHomeo E x) = x := involutive x

theorem image_closedBall (ε : ℝ) (h : 0 < ε) : inversionHomeo E '' (point '' closedBall (0 : E) ε) =
    (point '' ball (0 : E) ε⁻¹)ᶜ := by
  ext x; rw [Homeomorph.image_eq_preimage_symm]; change extendedInv x ∈ point '' closedBall (0 : E) ε ↔ x ∉ point '' ball (0 : E) ε⁻¹
  induction x using OnePoint.rec with
  | infty => exact iff_of_true (point_mem (0:E) |>.2 (mem_closedBall_self h.le)) infty_notMem_image
  | coe x =>
    rcases eq_or_ne x 0 with rfl|e
    · change inversionHomeo E (point 0) ∈ point '' closedBall (0 : E) ε ↔ _
      rw [map_zero]; exact iff_of_false infty_notMem_image (fun u => u ((point_mem _).2 (mem_ball_self (inv_pos.mpr h))))
    rw [extendedInv_coe, ite_eq_right e]
    change point (inversion x) ∈ point '' closedBall (0 : E) ε ↔ point x ∉ point '' ball (0 : E) ε⁻¹; rw [point_mem, point_mem, mem_ball_zero_iff, mem_closedBall_zero_iff, norm_inversion, not_lt]
    constructor
    · intro m; simpa using inv_anti₀ (inv_pos.mpr (norm_pos_iff.mpr e)) m
    intro m; simpa using inv_anti₀ (inv_pos.mpr h) m

theorem image_sphere (ε : ℝ) (h : 0 < ε) : inversionHomeo E '' (point '' Metric.sphere (0 : E) ε) =
    point '' Metric.sphere (0 : E) ε⁻¹ := by
  ext x; rw [Homeomorph.image_eq_preimage_symm]; change extendedInv x ∈ point '' Metric.sphere (0 : E) ε ↔ _
  induction x using OnePoint.rec with
  | infty => exact iff_of_false (fun u => h.ne' (by simpa using Eq.symm (mem_sphere_zero_iff_norm.mp ((point_mem 0).1 u)))) infty_notMem_image
  | coe x =>
    rcases eq_or_ne x 0 with rfl|e
    · change inversionHomeo E (point 0) ∈ point '' Metric.sphere (0 : E) ε ↔ _
      rw [map_zero]; exact iff_of_false infty_notMem_image (fun u => (inv_pos.mpr h).ne (by simpa using mem_sphere_zero_iff_norm.mp ((point_mem 0).1 u)))
    rw [extendedInv_coe, ite_eq_right e]; change point (inversion x) ∈ point '' Metric.sphere (0 : E) ε ↔ point x ∈ point '' Metric.sphere (0 : E) ε⁻¹; rw [point_mem, point_mem, mem_sphere_zero_iff_norm, norm_inversion, mem_sphere_zero_iff_norm, inv_eq_iff_eq_inv]

scoped instance metric : MetricSpace (OnePoint E) := by
  letI : MetrizableSpace (OnePoint E) := (onePointEquivSphereOfFinrankEq (V := E) (ι := Fin (Module.finrank ℝ E+1))
    (by simp)).isEmbedding.metrizableSpace
  exact TopologicalSpace.metrizableSpaceMetric _

theorem polar_charts (_d : Module.finrank ℝ E = n) (x : OnePoint E) :
    ∃ e : E→OnePoint E, IsOpenEmbedding e ∧ x ∈ range e := by
  induction x using OnePoint.rec with
  | infty => exact ⟨inversionHomeo E ∘ point,(inversionHomeo E).isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe, 0, map_zero⟩
  | coe x => exact ⟨point,OnePoint.isOpenEmbedding_coe,x,rfl⟩

theorem manifoldPoint (d : Module.finrank ℝ E = n) (x : OnePoint E) : ManifoldPoint n x := by
  obtain ⟨p, k, b, rfl⟩ := polar_charts d x; exact ManifoldPoint.of_model d k _

scoped instance locallyPathConnectedSpace : LocallyPathConnectedSpace (OnePoint E) := by
  constructor; intro x; rw [hasBasis_self]
  obtain ⟨p, k, b, rfl⟩ := polar_charts rfl x
  intro U h
  obtain ⟨s, ⟨v, h⟩, d⟩ :=
    (path_connected_basis b).mem_iff.mp (k.continuous.continuousAt.preimage_mem_nhds h)
  exact ⟨_, k.isOpenMap.image_mem_nhds v, h.image k.continuous, image_subset_iff.mpr d⟩

end

end OAI.Topology.InvarianceOfDomain.OnePointInversion

namespace OAI.Topology.InvarianceOfDomain

open Function Set _root_.Topology TopologicalSpace Metric Filter

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local notation "S"=> Metric.sphere (0:E) 1

theorem simplyConnected_punctured (d : Module.finrank ℝ E = 4) :
    IsSimplyConnected ({0}ᶜ : Set E) := by
  let t :=
    ContinuousLinearEquiv.ofFinrankEq (show Module.finrank ℝ E =
        Module.finrank ℝ HomologySphere.Model4 from
    d.trans (by simp [HomologySphere.Model4]))
  have h :=
    AlgebraicTopology.SingularHomology.Spheres.punctureHomeomorph t.toHomeomorph
      (show t 0 = 0 from t.map_zero)
  exact h.toHomotopyEquiv.simplyConnectedSpace_iff.mpr HomologySphere.puncturedModel.simplyConnected

private def prodContractibleEquiv (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [ContractibleSpace Y] :
    ContinuousMap.HomotopyEquiv (X × Y) X :=
  (Homeomorph.prodComm _ _).toHomotopyEquiv.trans (AlgebraicTopology.SingularHomology.contractLeft X
      Y)

private theorem simplyConnected_prod_Ioo (d : Module.finrank ℝ E = 4) {a b : ℝ} (k : a < b) :
    SimplyConnectedSpace (S × Ioo a b) := by
  let : ContractibleSpace ↥(Ioo a b) := (convex_Ioo ..).contractibleSpace (nonempty_Ioo.mpr k)
  let : ContractibleSpace ↥(Ioi (0 : ℝ)) := (convex_Ioi ..).contractibleSpace (nonempty_Ioi)
  exact (prodContractibleEquiv _ _).simplyConnectedSpace_iff.mpr
    (((homeomorphUnitSphereProd E).toHomotopyEquiv.trans
    (prodContractibleEquiv _ _)).simplyConnectedSpace_iff.mp (simplyConnected_punctured d))

abbrev positiveRay := Ioi (0 : ℝ)

def polarMap (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (x : ↥(Metric.sphere (0 : E) 1) ×
      positiveRay) :=
  x.2.val • x.1.val

omit [FiniteDimensional ℝ E] in
theorem polarMap_openEmbedding : IsOpenEmbedding (polarMap E) :=
  isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp
  (homeomorphUnitSphereProd E).symm.isOpenEmbedding

omit [FiniteDimensional ℝ E] in
theorem range_polarMap : range (polarMap E) = ({0}ᶜ : Set E) := by
  change range (Subtype.val ∘ (homeomorphUnitSphereProd E).symm) = _
  rw [range_comp, (homeomorphUnitSphereProd E).symm.surjective.range_eq]; simp; rfl

theorem simplyConnected_annulus (d : Module.finrank ℝ E = 4) {a b : ℝ} (h : 0 ≤ a) (k : a < b) :
    IsSimplyConnected (ball (0 : E) b \ closedBall 0 a) := by
  let B := S × Ioo a b
  have h' : Ioo a b ⊆ Ioi 0 := fun x c => lt_of_le_of_lt h c.1
  let f := polarMap E ∘ (Prod.map (id : ↥S→ _) (Set.inclusion h'))
  have rr : range f = ball (0 : E) b \ closedBall 0 a := by
    ext x; constructor
    · rintro ⟨⟨u, v⟩, rfl⟩; rw [Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff]
      dsimp [f, polarMap]; rw [norm_smul_of_nonneg (le_of_lt (show 0 < v.val from h' v.prop)), mem_sphere_zero_iff_norm.mp u.prop, mul_one]; exact ⟨v.prop.2, not_le.mpr v.prop.1⟩
    rintro ⟨v, t⟩; have w : a < ‖x‖ := lt_of_not_ge (mt mem_closedBall_zero_iff.mpr t)
    have h0 := lt_of_le_of_lt h w
    exact ⟨(⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (by rw [norm_smul_of_nonneg (by positivity)]; exact inv_mul_cancel₀ h0.ne')⟩, ⟨‖x‖, w, mem_ball_zero_iff.mp v⟩), smul_inv_smul₀ h0.ne' x⟩
  rw [← rr]; exact ((polarMap_openEmbedding (E := E)).toIsEmbedding.comp ((IsEmbedding.id.prodMap (IsEmbedding.inclusion h')))).toHomeomorph.toHomotopyEquiv.simplyConnectedSpace_iff.mp (simplyConnected_prod_Ioo d k)

open OnePointInversion
open scoped OnePoint OnePointInversion

theorem simplyConnected_onePoint (d : Module.finrank ℝ E = 4) :
    SimplyConnectedSpace (OnePoint E) := by
  let U := (({∞} : Set (OnePoint E))ᶜ)
  let V := (({point (0 : E)} : Set (OnePoint E))ᶜ)
  have e : U = range (point (E := E)) := OnePoint.compl_infty
  have k : V = inversionHomeo E '' U := by
    simp_rw [U, V, Homeomorph.image_compl, image_singleton, map_infty]
  let : SimplyConnectedSpace U :=
    e.symm ▸
      OnePoint.isOpenEmbedding_coe.toIsEmbedding.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace_iff.mp
    (inferInstance : SimplyConnectedSpace E)
  let : SimplyConnectedSpace V :=
    k.symm ▸ ((inversionHomeo E).isSimplyConnected_image (s := U)).mpr ‹SimplyConnectedSpace U›
  let : PathConnectedSpace ↥(U ∩ V) := by
    have q : U∩V = point '' ({0}ᶜ : Set E) := by
      ext x; induction x using OnePoint.rec with
      | infty => exact iff_of_false (fun h=> h.1 rfl) infty_notMem_image
      | coe x =>
        change (point x ∈ _ ∧ point x ≠ point 0) ↔ point x ∈ _
        rw [point_mem]; exact (and_iff_right (OnePoint.coe_ne_infty x)).trans (not_congr OnePoint.coe_eq_coe)
    exact isPathConnected_iff_pathConnectedSpace.mp
      ((q.symm ▸ (simplyConnected_punctured d).isPathConnected.image
      OnePoint.continuous_coe) : IsPathConnected (U∩V))
  exact HomologySphere.simplyConnected_union isOpen_compl_singleton isOpen_compl_singleton
    (eq_univ_of_forall (fun x : OnePoint E => show x ∈ U∪V from by
      by_cases e : x=∞; exact Or.inr (e.symm ▸ (show ∞∈ V from OnePoint.infty_ne_coe _)); exact Or.inl e))

end

end OAI.Topology.InvarianceOfDomain

namespace OAI.Topology.InvarianceOfDomain

open Function Set _root_.Topology TopologicalSpace Metric Filter

noncomputable section

variable {X : Type} [TopologicalSpace X] {A U : Set X} {ι : Type*} {n : ℕ}

theorem interior_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (S : Set X) {f : X→Y}
    (p : IsOpenEmbedding f) : interior (f '' S) = f '' interior S := by
  apply subset_antisymm _ (p.isOpenMap.image_interior_subset _)
  intro x h; obtain ⟨x, k, rfl⟩ := interior_subset h
  refine mem_image_of_mem _ (mem_interior_iff_mem_nhds.mpr ?_); rw [← preimage_image_eq S p.injective]
  exact p.continuous.continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp h)

def IsChartBall (n : ℕ) (A : Set X) : Prop := ∃ e : Cell.ModelSpace n → X, IsOpenEmbedding e ∧
  A = e '' Metric.closedBall 0 1

namespace IsChartBall

theorem image_closedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    (d : Module.finrank ℝ E = n) {e : E→X} (k : IsOpenEmbedding e) (x : E) {r : ℝ} (p : 0 < r) :
    IsChartBall n (e '' closedBall x r) := by
  let f :=
    (ContinuousLinearEquiv.ofFinrankEq (show Module.finrank ℝ E = Module.finrank ℝ
          (Cell.ModelSpace n) from
    d.trans (by simp [Cell.ModelSpace]))).toHomeomorph
  let T := closedBall x r
  -- Convex image argument.
  have h (C : Set E) [Nonempty C] (hC : Convex ℝ C) : Convex ℝ (f '' C) :=
    hC.linear_image (ContinuousLinearEquiv.ofFinrankEq (show Module.finrank ℝ E = Module.finrank ℝ (Cell.ModelSpace n) from
      d.trans (by simp [Cell.ModelSpace])) : E →ₗ[ℝ] Cell.ModelSpace n)
  have b : x∈interior T := by rw [interior_closedBall x p.ne']; exact mem_ball_self p
  have : Nonempty ↥T := (nonempty_coe_sort.mpr ⟨x, interior_subset b⟩)
  have a := (isCompact_closedBall x r).image f.continuous
  obtain ⟨m, -, v, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (h T (convex_closedBall ..)) (by rw [← Homeomorph.image_interior]; exact ⟨f x, mem_image_of_mem _ b⟩)
    a.isBounded
  rw [a.isClosed.closure_eq] at v
  let j := f.trans m
  refine ⟨e ∘ j.symm, k.comp j.symm.isOpenEmbedding, ?_⟩
  rw [← v, show m '' (f '' T) = j '' T from (image_comp ..).symm]
  rw [image_comp, j.image_symm, preimage_image_eq _ j.injective]

variable (p : IsChartBall n A)
include p

theorem compact : IsCompact A :=
  p.choose_spec.2 ▸ ((isCompact_closedBall ..).image p.choose_spec.1.continuous)

theorem simplyConnected_interior : IsSimplyConnected (interior A) := by
  obtain ⟨f, h, rfl⟩ := p
  rw [interior_image _ h, interior_closedBall _ one_ne_zero]
  apply h.toIsEmbedding.isSimplyConnected_image.mpr
  let _ := (convex_ball (0 : Cell.ModelSpace n) 1).contractibleSpace ⟨0, mem_ball_self zero_lt_one⟩
  unfold IsSimplyConnected; infer_instance

end IsChartBall

namespace IsChartBall
variable [T2Space X] [LocallyPathConnectedSpace X]

omit [T2Space X] [LocallyPathConnectedSpace X] in
private lemma simplyConnected_preimage_subtype {S : Set X} (p : S ⊆ U) :
    IsSimplyConnected ((Subtype.val : U→X) ⁻¹' S) ↔ IsSimplyConnected S := by
  rw [← (show IsEmbedding (Subtype.val : U→X) from IsEmbedding.subtypeVal).isSimplyConnected_image,
    image_preimage_eq_of_subset (show S⊆ range Subtype.val from by simpa using p)]

theorem simplyConnected_diff (t : IsChartBall 4 A) (p : IsSimplyConnected U) (o : IsOpen U)
    (i : A ⊆ U) :
    IsSimplyConnected (U \ A) := by
  obtain ⟨f, k, e⟩ := t
  have H : IsClosed A := (show IsCompact A from by rw [e]; exact (isCompact_closedBall ..).image k.continuous).isClosed
  obtain ⟨δ, δp, w⟩ :=
    (isCompact_closedBall (0 : Cell.ModelSpace 4) 1).exists_thickening_subset_open
    (o.preimage k.continuous) (image_subset_iff.mp (subset_trans (subset_of_eq e.symm) i))
  rw [thickening_closedBall δp zero_le_one] at w
  let V := f '' ball (0 : Cell.ModelSpace 4) (δ+1)
  have v : V ⊆ U := image_subset_iff.mpr w
  let _ := o.locallyPathConnectedSpace
  let _ := p.simplyConnectedSpace
  have a : A ⊆ V := by
    rw [e]; exact image_mono (closedBall_subset_ball (by linarith))
  have tst : IsSimplyConnected V := k.toIsEmbedding.isSimplyConnected_image.2 (by
    have :=
      (convex_ball (0 : Cell.ModelSpace 4) (δ+1)).contractibleSpace
        (nonempty_ball.mpr (by linarith))
    unfold IsSimplyConnected; infer_instance)
  let u : Set U := Subtype.val ⁻¹' (U \ A)
  let w' : Set U := Subtype.val ⁻¹' V
  have : SimplyConnectedSpace w' := (simplyConnected_preimage_subtype v).mpr tst
  have : SimplyConnectedSpace ↥(u∩ w') := by
    change IsSimplyConnected _; rw [← show Subtype.val ⁻¹' ((U \ A)∩V) = u∩w' from preimage_inter,
      simplyConnected_preimage_subtype (inter_subset_right.trans v), show ((U \ A)∩V) = V \ A from ?_]
    · rw [e, ← image_sdiff k.injective]; exact k.toIsEmbedding.isSimplyConnected_image.mpr
        (simplyConnected_annulus (by simp [Cell.ModelSpace]) zero_le_one (by linarith))
    exact Set.ext fun x => ⟨fun p => ⟨p.2, p.1.2⟩, fun p => ⟨⟨v p.1, p.2⟩, p.1⟩⟩
  refine (simplyConnected_preimage_subtype (show U\A ⊆ U from sdiff_subset)).mp
    (HomologySphere.simplyConnected_of_cover (U := u) (V := w')
    ((o.sdiff H).preimage continuous_subtype_val)
    ((k.isOpenMap _ isOpen_ball).preimage continuous_subtype_val)
    (eq_univ_of_forall fun y => ?_))
  by_cases v : y.val ∈ A; exact Or.inr (a v); exact Or.inl ⟨y.prop, v⟩

theorem simplyConnected_diff_finset (p : IsSimplyConnected U) (o : IsOpen U) {c : ι → Set X}
    (z : ∀ i, IsChartBall 4 (c i)) (h : Pairwise (Disjoint on c)) (d : ∀ i, c i ⊆ U ∨
        Disjoint (c i) U) (I : Set ι) (w : I.Finite) :
    IsSimplyConnected (U \ ⋃ i ∈ I, c i) := by
  induction I, w using Set.Finite.induction_on with
  | empty => simpa
  | @insert u s k m a =>
    let C := ⋃ i ∈ s, c i
    rw [biUnion_insert, union_comm, ← sdiff_sdiff]
    rcases d u with t|t
    · apply (z u).simplyConnected_diff a (o.sdiff (m.isClosed_biUnion
            (fun i _ => (z i).compact.isClosed)))
      intro x v; refine ⟨t v, fun t => ?_⟩
      obtain ⟨j, g, w⟩ := mem_iUnion₂.mp t
      exact disjoint_left.mp (h (show u ≠ j by rintro rfl; contradiction)) v w
    rwa [sdiff_eq_left.mpr (t.symm.mono_left sdiff_subset)]

end IsChartBall

end

end OAI.Topology.InvarianceOfDomain
