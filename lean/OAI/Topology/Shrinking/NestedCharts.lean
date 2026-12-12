import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.ContinuousMap.Compact
import OAI.Topology.Shrinking.Comparison

/-!
Nested charts allow one decomposition to be copied into a small ball. The resulting projection
agrees with the original outside the chart.
-/

namespace OAI.Topology.Shrinking

open Set Function _root_.Topology TopologicalSpace Metric Filter
open scoped NNReal

noncomputable section

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {b a : Cell.Ball E} {r : ℝ}

lemma preserves_support (p : X ≃ₜ X) {U : Set X} (h : ∀ x, x ∉ U → p x = x) (x : X) :
    p x ∈ U ↔ x ∈ U := by
  by_cases xU : x ∈ U
  · refine iff_of_true ?_ xU; by_contra q; exact q ((p.injective (h _ q).symm) ▸ xU)
  rw [h x xU]

private theorem move_in_ball {x y : E} (d : dist y x < r) :
    ∃ t : E ≃ₜ E, t x = y ∧ ∀ z, z ∉ ball x r → t z = z := by
  have h : 0 < r := lt_of_le_of_lt dist_nonneg d
  let m := r⁻¹ • (y-x)
  have f : ‖m‖ < 1 := by rw [dist_eq_norm] at d; simpa [m,norm_smul_of_nonneg (inv_pos.mpr h).le,
    ← div_eq_inv_mul, div_lt_one h] using d
  let θ (z : E) := max (r-dist z x) 0
  let i := ContinuousLinearEquiv.refl ℝ E
  let F (z : E) := z + θ z • m
  have g : ApproximatesLinearOn F (i : E →L[ℝ] E) univ ‖m‖₊ := by
    intro a _ b _
    change ‖a + θ a • _ - (b+θ b • _) - (a-b)‖ ≤ ‖m‖ * ‖a-b‖
    rw [show a + θ a • _ - (b+θ b • _) - (a-b) = (θ a-θ b) • m by rw [sub_smul]; abel,
      norm_smul, Real.norm_eq_abs, mul_comm]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply le_trans (abs_max_sub_max_le_abs ..)
    rw [sub_sub_sub_cancel_left, abs_sub_comm, ← dist_eq_norm]; apply abs_dist_sub_le
  have k : Subsingleton E ∨ ‖m‖₊ < ‖(i.symm : E →L[ℝ] E)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial E with e|e; exact Or.inl e
    right; change _ < ‖(ContinuousLinearMap.id ℝ E)‖₊⁻¹
    rw [ContinuousLinearMap.nnnorm_id, inv_one]; exact_mod_cast f
  refine ⟨g.toHomeomorph F k, ?_, fun z b => ?_⟩
  · change x + θ x • m = y; rw [show θ x = r by simp [θ, h.le]]; simp [m, h.ne']
  change z + θ z • _ = _; rw [show θ z = 0 from max_eq_right (sub_nonpos.mpr (le_of_not_gt b))]; simp

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem preserves_unitBox {U : Set E} (t : E ≃ₜ E) (h : U ⊆ Cell.unitBox E)
    (s : ∀ z, z ∉ U → t z = z) : ∀ x, x ∈ Cell.unitBox E ↔ t x ∈ Cell.unitBox E := by
  intro x; by_cases b : x ∈ U
  · exact iff_of_true (h b) (h ((preserves_support t s x).mpr b))
  rw [s x b]

/-- Move one point of the closed ball to another by a homeomorphism supported near the first
point. -/
theorem recenter (h : ball b.val r ⊆ Cell.unitBox E) (d : dist a b < r) :
    ∃ t : Cell.Ball E ≃ₜ Cell.Ball E, t b = a ∧ ∀ x, r ≤ dist x b → t x = x := by
  obtain ⟨t, u, v⟩ := move_in_ball (x := b.val) (y := a.val) (r := r) d
  exact ⟨t.subtype (preserves_unitBox t h v), Subtype.ext u, fun x k => Subtype.ext
      (v x.val (not_lt.mpr k))⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma dist_center (x : Cell.Ball E) : dist x Cell.center = ‖x.val‖ := by rw [Subtype.dist_eq]; exact dist_zero_right ..

/-- Move the center to any interior point while fixing the boundary pointwise. -/
theorem recenter_all (x : Cell.Ball E) (h : x ∉ Cell.ballBoundary) :
    ∃ t : Cell.Ball E ≃ₜ Cell.Ball E, t Cell.center = x ∧ ∀ y ∈ (Cell.ballBoundary :
        Set (Cell.Ball E)), t y = y := by
  obtain ⟨t, u, v⟩ := recenter (r := 1) ball_subset_closedBall (show dist x Cell.center < 1 from
    (dist_center x).symm ▸ (Cell.not_mem_ballBoundary_iff x).1 h)
  exact ⟨t, u, fun x h => v x ((dist_center x).symm ▸ ge_of_eq h)⟩

omit [FiniteDimensional ℝ E] in
lemma eventually_ball_subset (u : b ∉ Cell.ballBoundary) :
    ∀ᶠ r : ℝ in 𝓝 0, ball b.val r ⊆ Cell.unitBox E := by
  have V : (Cell.unitBox E) ∈ 𝓝 b.val := mem_interior_iff_mem_nhds.mp (by
    rw [Cell.unitBox, interior_closedBall _ one_ne_zero]; exact mem_ball_zero_iff.mpr ((Cell.not_mem_ballBoundary_iff b).1 u))
  obtain ⟨r, j, k⟩ := Metric.mem_nhds_iff.mp V
  exact ((gt_mem_nhds j) : {x : ℝ | _} ∈ 𝓝 _).mono fun t a => subset_trans (ball_subset_ball (show t < r from a).le) k

end

end OAI.Topology.Shrinking

namespace OAI.Topology.Shrinking

open Set Function _root_.Topology TopologicalSpace Filter Metric

noncomputable section
variable {X : Type*} [MetricSpace X] [CompactSpace X]

private abbrev supportedPairs (S : Set X) :=
  {p : C(X,X) × C(X,X) | (∀ x, p.1 (p.2 x) = x ∧ p.2 (p.1 x) = x) ∧
    (∀ x ∉ S, p.1 x = x ∧ p.2 x = x)}

private theorem isClosed_supportedPairs (U : Set X) : IsClosed (supportedPairs U) := by
  rw [supportedPairs, ofPred_and]
  apply IsClosed.inter
  · simp_rw [ofPred_forall]
    refine isClosed_iInter (fun x => ?_)
    exact (isClosed_eq (continuous_fst.eval ((continuous_snd).eval continuous_const))
        continuous_const).inter
      (isClosed_eq (continuous_snd.eval (continuous_fst.eval continuous_const)) continuous_const)
  simp_rw [ofPred_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun _ => (isClosed_eq
      (continuous_fst.eval continuous_const)
    continuous_const).inter (isClosed_eq (continuous_snd.eval continuous_const) continuous_const)

private def toHomeo {S : Set X} (p : supportedPairs S) : X ≃ₜ X := {
  toFun := p.val.1
  invFun := p.val.2
  continuous_toFun := p.val.1.continuous
  continuous_invFun := p.val.2.continuous
  left_inv := fun x => (p.prop.1 x).2
  right_inv := fun x => (p.prop.1 x).1 }

private def ofHomeo {S : Set X} (p : X ≃ₜ X) (h : ∀ x, x ∉ S → p x = x) : ↥(supportedPairs S) :=
  ⟨(p, p.symm), fun x => ⟨p.apply_symm_apply x, p.symm_apply_apply x⟩,
    fun x k => ⟨h x k, p.symm_apply_eq.mpr (h x k).symm⟩⟩

private def inversePair {S : Set X} (p : supportedPairs S) : ↥(supportedPairs S) :=
  ⟨p.val.swap, fun x => (p.prop.1 x).symm, fun x h => (p.prop.2 x h).symm⟩

def HasSmallDisplacements (U : Set X) := ∀ V : Set X, IsOpen V → Dense V → ∀ x ∈ U, ∀ ε > (0 : ℝ),
    ∃ p : X ≃ₜ X, p x ∈ V ∧ (∀ y, y ∉ U → p y = y) ∧ ∀ x, dist x (p x) < ε

/-- Move points of `A` off the closure of `B` and, under the inverse motion, points of `B` off
the closure of `A`. -/
theorem separate_nowhereDense {U A B : Set X} (w : HasSmallDisplacements U) (a : A.Countable)
    (b : B.Countable)
    (c : IsNowhereDense A) (d : IsNowhereDense B) :
    ∃ f : X ≃ₜ X, (∀ x, x ∉ U → f x = x) ∧
      (∀ x ∈ A, x ∈ U → f x ∉ closure B) ∧ (∀ x ∈ B, x ∈ U → f.symm x ∉ closure A) := by
  let S (x : X) (E : Set X) := {p : supportedPairs U | toHomeo p x ∈ E}
  let K (x : X) (E : Set X) := {p : supportedPairs U | (toHomeo p).symm x ∈ E}
  have W {x : X} {V : Set X} (u : IsOpen V) (v : Dense V) (g : x ∈ U) : Dense (S x V) := by
    intro p; rw [Metric.mem_closure_iff]; intro ε h
    obtain ⟨r, k, i⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous (toHomeo p).symm.continuous) ε h
    obtain ⟨q, c, d, v⟩ :=
      w V u v (toHomeo p x) ((preserves_support _ (fun a b => (p.prop.2 a b).1) _).mpr g)
      (min r ε) (lt_min k h)
    let s := ofHomeo (S := U) ((toHomeo p).trans q) (fun x h => by
      rw [Homeomorph.trans_apply, show toHomeo p x = x from (p.prop.2 x h).1]; exact d _ h)
    refine ⟨s, c, max_lt ((ContinuousMap.dist_lt_iff h).mpr ?_)
        ((ContinuousMap.dist_lt_iff h).mpr ?_)⟩
    · exact fun z => (v (toHomeo p z)).trans_le (min_le_right ..)
    intro x; change dist ((toHomeo p).symm x) ((toHomeo p).symm (q.symm x)) < _
    apply i; simpa [dist_comm] using (v (q.symm x)).trans_le (min_le_left r ε)
  have Q {x : X} {V : Set X} (u : IsOpen V) (v : Dense V) (g : x ∈ U) : Dense (K x V) := by
    intro p; rw [Metric.mem_closure_iff]; intro ε h
    obtain ⟨q, b, e⟩ := Metric.mem_closure_iff.mp (W u v g (inversePair p)) ε h
    refine ⟨inversePair q, b, ?_⟩; rw [Subtype.dist_eq, Prod.dist_eq, max_comm]; exact e
  have := isClosed_supportedPairs U
  have : CompleteSpace ↥(supportedPairs U) := IsClosed.completeSpace_coe
  have : BaireSpace (supportedPairs U) := BaireSpace.of_completelyPseudoMetrizable
  have : Nonempty ↥(supportedPairs U) := ⟨ofHomeo (Homeomorph.refl X) (fun _ _ => rfl)⟩
  let L := ⋂ x ∈ A ∩ U, S x (closure B)ᶜ
  let R := ⋂ x ∈ B ∩ U, K x (closure A)ᶜ
  have L' {x V} (t : IsOpen V) : IsOpen (S x V) :=
    t.preimage ((continuous_fst.comp continuous_subtype_val).eval continuous_const)
  have R' {x V} (t : IsOpen V) : IsOpen (K x V) :=
    t.preimage ((continuous_snd.comp continuous_subtype_val).eval continuous_const)
  have lS : A ∩ U |>.Countable := a.mono inter_subset_left
  have rS : B ∩ U |>.Countable := b.mono inter_subset_left
  have l : L ∈ residual ↥(supportedPairs U) := (countable_bInter_mem lS).2 (fun x k =>
    residual_of_dense_Gδ (L' isClosed_closure.isOpen_compl).isGδ
      (W isClosed_closure.isOpen_compl (interior_eq_empty_iff_dense_compl.mp d) k.2))
  have r : R ∈ residual ↥(supportedPairs U) := (countable_bInter_mem rS).2 (fun x k =>
    residual_of_dense_Gδ (R' isClosed_closure.isOpen_compl).isGδ
      (Q isClosed_closure.isOpen_compl (interior_eq_empty_iff_dense_compl.mp c) k.2))
  obtain ⟨p, a, b⟩ := (dense_of_mem_residual (inter_mem l r)).nonempty
  exact ⟨toHomeo p, fun x h => (p.prop.2 x h).1, fun _ k c => mem_iInter₂.mp a _ ⟨k, c⟩,
    fun _ k c => mem_iInter₂.mp b _ ⟨k, c⟩⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem smallDisplacements_ball {U : Set (Cell.Ball E)} (o : IsOpen U)
    (h : U ⊆ Cell.ballBoundaryᶜ) :
    HasSmallDisplacements U := by
  intro V v d x e ε k
  obtain ⟨r, l, m⟩ := Metric.mem_nhds_iff.mp (o.mem_nhds e)
  obtain ⟨a, b, b1, b2⟩ : ∃ a > (0 : ℝ), a < min r (ε/2) ∧ ball x.val a ⊆ Cell.unitBox E := by
    have p1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < min r (ε/2) ∧ ball x.val t ⊆ Cell.unitBox E :=
      nhdsWithin_le_nhds (Eventually.and (gt_mem_nhds (lt_min l (half_pos k))) (eventually_ball_subset (h e)))
    exact ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).and p1).exists
  obtain ⟨y, u, f⟩ := d.inter_open_nonempty (ball x a) isOpen_ball ⟨x, by simpa⟩
  obtain ⟨p, L, g⟩ := recenter b2 (show dist y x < a from u)
  have F : ∀ z, z ∉ ball x a → p z = z := fun z t => g z (le_of_not_gt t)
  refine ⟨p, L.symm ▸ f, fun z e => F z (fun h => e (m (ball_subset_ball (show a ≤ r from
    b1.le.trans (min_le_left ..)) h))), fun b' => ?_⟩
  by_cases d : b' ∈ ball x a
  · have j : dist b' x < a := d; have l : dist (p b') x < a := (preserves_support p F b').mpr d
    have k := dist_triangle_right b' (p b') x; have h := b1.trans_le (min_le_right ..); linarith
  rwa [F b' d, dist_self]

end

end OAI.Topology.Shrinking

namespace OAI.Topology.Shrinking

open Set Function _root_.Topology TopologicalSpace Filter Metric

noncomputable section
variable {X : Type*} [MetricSpace X] {bX U A : Set X} {x : X}

structure NestedChart (bX A destination : Set X) (x : X) where
  closedOuter : Set X
  openOuter : Set X
  closedInner : Set X
  openInner : Set X
  isClosed_outer : IsClosed closedOuter
  isClosed_inner : IsClosed closedInner
  isOpen_outer : IsOpen openOuter
  isOpen_inner : IsOpen openInner
  outer_subset : closedOuter ⊆ destination
  inner_subset_closed : openInner ⊆ closedInner
  closedInner_subset : closedInner ⊆ openOuter
  outer_subset_closed : openOuter ⊆ closedOuter
  mem_inner : x ∈ openInner
  outer_boundary_disjoint : Disjoint (closedOuter \ openOuter) A
  inner_boundary_disjoint : Disjoint (closedInner \ openInner) A
  compress : X → X
  embed : IsClosedEmbedding compress
  range_eq : range compress = closedOuter
  preimage_openOuter : compress ⁻¹' openOuter = bXᶜ
  fixes_inner (x : X) : x ∈ closedInner → compress x = x
  image_avoids_closure (x : X) : x ∈ openOuter \ closedInner → x ∈ compress '' A → x ∉ closure A
  avoids_image_closure (x : X) : x ∈ openOuter \ closedInner → x ∈ A → x ∉ closure (compress '' A)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private def radiusMap (a b : ℝ) (t : ℝ) := min t (a + ((b - a)/(1 - a)) * (t-a))

private def radialCompression (a b : ℝ) (z : E) := (radiusMap a b ‖z‖ / ‖z‖) • z

variable {a b : ℝ} (d : 0 < a) (v : a < b) (h : b < 1)
include d v h
omit d v h in
private theorem radiusMap_one (_d : 0 < a) (v : a < b) (h : b < 1) : radiusMap a b 1 = b := by
  have e : 0 < 1-a := by linarith
  unfold radiusMap; rw [div_mul_cancel₀ _ e.ne', add_sub_cancel, min_eq_right h.le]

private theorem radiusMap_of_le {t} (g : t ≤ a) : radiusMap a b t = t := by
  have f : (b-a)/(1-a) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  apply min_eq_left; nlinarith

omit d v h in
private theorem strictMono_radiusMap (_d : 0 < a) (v : a < b) (h : b < 1) :
    StrictMono (radiusMap a b) := by
  intro t s k; unfold radiusMap
  have f : 0 < (b-a)/(1-a) := div_pos (by linarith) (by linarith)
  apply lt_min ((min_le_left ..).trans_lt k)
  exact (min_le_right ..).trans_lt (by gcongr)

omit [FiniteDimensional ℝ E] in
private theorem norm_radialCompression {z : E} : ‖radialCompression a b z‖ = radiusMap a b ‖z‖ := by
  have l := radiusMap_of_le d v h d.le
  rcases eq_or_ne z 0 with rfl|e
  · simp [radialCompression, l]
  have g := norm_pos_iff.mpr e
  have H := (strictMono_radiusMap d v h) g
  rw [l] at H
  rw [radialCompression, norm_smul_of_nonneg (div_nonneg H.le g.le), div_mul_cancel₀ _ g.ne']

omit [FiniteDimensional ℝ E] in
private theorem radialCompression_of_le {z : E} (c : ‖z‖ ≤ a) : radialCompression a b z = z := by
  rcases eq_or_ne z 0 with rfl|e; simp [radialCompression]
  simp [radialCompression, radiusMap_of_le d v h c, norm_ne_zero_iff.mpr e]

omit [FiniteDimensional ℝ E] in
private theorem continuous_radialCompression : Continuous (radialCompression a b : E → E) := by
  apply continuous_iff_continuousAt.mpr; intro x
  by_cases g : x = 0
  · subst x; apply continuousAt_id.congr_of_eventuallyEq
    filter_upwards [ball_mem_nhds (0 : E) d] with x hX using radialCompression_of_le d v h
      (mem_ball_zero_iff.mp hX).le
  unfold radialCompression radiusMap; fun_prop (disch := exact norm_ne_zero_iff.mpr g)

omit [FiniteDimensional ℝ E] in
private theorem mapsTo_ball (x : E) (c : ‖x‖ ≤ 1) : ‖radialCompression a b x‖ ≤ b := by
  rw [norm_radialCompression d v h]
  exact ((strictMono_radiusMap d v h).monotone c).trans (le_of_eq (radiusMap_one d v h))

omit [FiniteDimensional ℝ E] in
private theorem surjOn_ball {x : E} (c : ‖x‖ ≤ b) :
    ∃ y : E, ‖y‖ ≤ 1 ∧ radialCompression a b y = x := by
  by_cases m : x = 0; subst x; exact ⟨0, by simp, by simp [radialCompression]⟩
  obtain ⟨t, u, k⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 from zero_le_one)
    (show ContinuousOn (radiusMap a b) _ from (show Continuous (radiusMap a b) from by unfold radiusMap; fun_prop).continuousOn)
    (show ‖x‖ ∈ _ from by rw [radiusMap_one d v h, radiusMap_of_le d v h d.le]; exact ⟨norm_nonneg _, c⟩)
  have f := norm_pos_iff.mpr m
  have g : 0 < t := by
    apply (strictMono_radiusMap d v h).lt_iff_lt.mp; rwa [radiusMap_of_le d v h d.le, k]
  have s : ‖(t/‖x‖) • x‖ = t := by
    rw [norm_smul_of_nonneg (div_nonneg g.le f.le), div_mul_cancel₀ _ f.ne']
  refine ⟨(t/‖x‖) • x, s.le.trans u.2, ?_⟩
  rw [radialCompression, s, k, smul_smul, show ‖x‖ / t * (t / ‖x‖) = 1 by field_simp, one_smul]

omit [FiniteDimensional ℝ E] in
private theorem injective_radialCompression : Injective (radialCompression a b : E → E) := by
  intro x y k
  have p :=
    (strictMono_radiusMap d v h).injective (((norm_radialCompression (z := x) d v h).symm.trans
          (congrArg Norm.norm k)).trans
    (norm_radialCompression d v h))
  rw [radialCompression, radialCompression, p] at k
  by_cases T : 0 < ‖y‖
  · exact smul_right_injective E (div_pos ((radiusMap_of_le d v h d.le) ▸
          (strictMono_radiusMap d v h) T) T).ne' k
  have t := le_antisymm (le_of_not_gt T) (norm_nonneg _)
  rw [norm_eq_zero.mp (p.trans t), norm_eq_zero.mp t]

omit d v h

theorem exists_nestedChart {x : Cell.Ball E} {A U : Set (Cell.Ball E)} (hU : U ∈ 𝓝 x)
    (o : U ⊆ Cell.ballBoundaryᶜ) (f : A.Countable)
    (s : IsNowhereDense A) : Nonempty (NestedChart Cell.ballBoundary A U x) := by
  obtain ⟨p, g, r⟩ := recenter_all x (o (mem_of_mem_nhds hU))
  let F := p.symm
  have V (x : Cell.Ball E) : p x ∉ Cell.ballBoundary ↔ x ∉ Cell.ballBoundary :=
    preserves_support p (U := Cell.ballBoundaryᶜ) (fun z => r z ∘ (by simp)) x
  have L : p ⁻¹' U ∈ 𝓝 Cell.center := p.continuous.continuousAt.preimage_mem_nhds (g.symm ▸ hU)
  obtain ⟨ε, k, i⟩ := Metric.mem_nhds_iff.mp L
  let cut (x : Cell.Ball E) := ‖(F x).val‖
  have c : Continuous cut := by unfold cut; fun_prop
  have W : ∀ d > (0 : ℝ), ∃ b ∈ Ioo 0 d, b ∉ cut '' A := fun d q =>
    (Set.Countable.dense_compl ℝ (f.image cut)).inter_open_nonempty (Ioo 0 d) isOpen_Ioo (nonempty_Ioo.mpr q)
  obtain ⟨b, rB, vb⟩ := W (min ε 1) (lt_min k zero_lt_one)
  obtain ⟨a, rA, va⟩ := W b rB.1
  have a0 : 0 < a := rA.1
  have h : a < b := rA.2
  have b1 := rB.2.trans_le (min_le_right ..)
  let t (z : Cell.Ball E) : Cell.Ball E :=
    ⟨radialCompression a b z.val, mem_closedBall_zero_iff.mpr ((mapsTo_ball a0 h b1 z.val (Cell.ball_bound z)).trans b1.le)⟩
  let τ := ⇑p ∘ t ∘ F
  have embed : IsClosedEmbedding τ := (show Continuous τ from p.continuous.comp
    (((continuous_radialCompression a0 h b1).comp continuous_subtype_val).subtype_mk (fun _ => (t _).prop) |>.comp
      F.continuous)).isClosedEmbedding (Injective.comp p.injective (Injective.comp (fun z y H =>
      Subtype.ext (injective_radialCompression a0 h b1 (congrArg Subtype.val (show t z = t y from H)))) F.injective))
  let B := cut ⁻¹' Iic b
  let bOpen := cut ⁻¹' Iio b
  let D := cut ⁻¹' Iic a
  have m (z : Cell.Ball E) : cut (τ z) = radiusMap a b (cut z) := by
    unfold cut τ F
    rw [Function.comp_apply, Homeomorph.symm_apply_apply]; exact norm_radialCompression a0 h b1
  have K : range τ = B := by
    ext z; constructor
    · rintro ⟨y, rfl⟩
      change cut (τ y) ≤ b; rw [m]
      exact (strictMono_radiusMap a0 h b1).monotone (Cell.ball_bound _) |>.trans
        (le_of_eq (radiusMap_one a0 h b1))
    intro k
    obtain ⟨y, s, r⟩ := surjOn_ball a0 h b1 k
    refine ⟨p ⟨y, mem_closedBall_zero_iff.mpr s⟩, ?_⟩
    unfold τ; simp only [Function.comp_apply, F, Homeomorph.symm_apply_apply]
    exact (congrArg p (Subtype.ext r)).trans (p.apply_symm_apply _)
  have aperture : bOpen ⊆ B := preimage_mono Iio_subset_Iic_self
  have cap : D ⊆ bOpen := preimage_mono (Iic_subset_Iio.mpr h)
  have W : B ⊆ U := by
    intro z d; have v : dist (F z) Cell.center < ε := by
      rw [dist_center]; exact (show cut z ≤ b from d).trans_lt (rB.2.trans_le (min_le_left ..))
    exact p.apply_symm_apply z ▸ i v
  let P := bOpen \ D
  have k : IsOpen P := (isOpen_Iio.preimage c).sdiff (isClosed_Iic.preimage c)
  obtain ⟨θ, R, rQ, W'⟩ :=
    separate_nowhereDense (U := P) (smallDisplacements_ball k (sdiff_subset.trans
          (aperture.trans (W.trans o))))
    (f.image τ) f (embed.toIsEmbedding.toIsInducing.isNowhereDense_image s) s
  have T (S : Set (Cell.Ball E)) (d : P ⊆ S) (x : Cell.Ball E) : θ x ∈ S ↔ x ∈ S :=
    preserves_support θ (fun _ h => R _ (notMem_subset d h)) x
  refine ⟨{
    closedOuter := B
    closedInner := D
    openOuter := bOpen
    openInner := cut ⁻¹' Iio a
    isClosed_outer := isClosed_Iic.preimage c
    isClosed_inner := isClosed_Iic.preimage c
    isOpen_outer := isOpen_Iio.preimage c
    isOpen_inner := isOpen_Iio.preimage c
    outer_subset := W
    inner_subset_closed := preimage_mono Iio_subset_Iic_self
    closedInner_subset := cap
    outer_subset_closed := aperture
    mem_inner := ?_
    outer_boundary_disjoint := disjoint_left.mpr (fun z h k => vb ⟨z, k, le_antisymm h.1 (le_of_not_gt h.2)⟩)
    inner_boundary_disjoint := disjoint_left.mpr (fun z h k => va ⟨z, k, le_antisymm h.1 (le_of_not_gt h.2)⟩)
    compress := θ ∘ τ
    embed := θ.isClosedEmbedding.comp embed
    range_eq := ?_
    preimage_openOuter := ?_
    fixes_inner := ?_
    image_avoids_closure := ?_
    avoids_image_closure := ?_ }⟩
  · change ‖(p.symm x).val‖ < a; rw [← g, p.symm_apply_apply]; simpa [Cell.center]
  · rw [range_comp, K]
    ext z; rw [← θ.apply_symm_apply z, θ.injective.mem_set_image, T B (sdiff_subset.trans aperture)]
  · ext z; change θ (τ z) ∈ bOpen ↔ _
    rw [T bOpen sdiff_subset]; change cut (τ z) < b ↔ _
    rw [m]
    trans radiusMap a b (cut z) < radiusMap a b 1
    · rw [radiusMap_one a0 h b1]
    rw [(strictMono_radiusMap a0 h b1).lt_iff_lt]
    exact ((Cell.not_mem_ballBoundary_iff (F z)).symm.trans (by simpa [F] using (V (F z)).symm))
  · intro z hD; change θ (τ z) = z
    rw [show τ z = z from (congrArg p (Subtype.ext (radialCompression_of_le a0 h b1 hD))).trans
        (p.apply_symm_apply _)]
    exact R _ (fun h => h.2 hD)
  · rintro z h1 a'; rw [image_comp] at a'; obtain ⟨y, h, rfl⟩ := a'
    exact rQ y h ((preserves_support θ R y).1 h1)
  intro z a k
  rw [image_comp, ← Homeomorph.image_closure]
  simpa [Homeomorph.image_eq_preimage_symm] using W' z k a

end

end OAI.Topology.Shrinking

namespace OAI.Topology.Shrinking

open Set Function _root_.Topology TopologicalSpace Filter Metric

noncomputable section

variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
    [CompactSpace X] [CompactSpace Y] [CompactSpace Z] {bX : Set X} {bY : Set Y} {bZ U S : Set Z}
      {c : Z}

omit [CompactSpace X] [CompactSpace Z] in
lemma BoundaryProjection.mem_boundary_iff (p : BoundaryProjection bX bZ) (x : X) :
    p.q x ∈ bZ ↔ x ∈ bX := by
  change x ∈ p.q ⁻¹' bZ ↔ _; rw [p.preimage_boundary]

omit [CompactSpace Z] in
lemma NestedChart.mem_closedOuter (s : NestedChart bZ S U c) (z : Z) :
    s.compress z ∈ s.closedOuter :=
  subset_of_eq s.range_eq (mem_range_self _)

omit [CompactSpace Z] in
lemma NestedChart.mem_openOuter_iff (s : NestedChart bZ S U c) (z : Z) :
    s.compress z ∈ s.openOuter ↔ z ∉ bZ := by
  change z ∈ s.compress ⁻¹' s.openOuter ↔ _; rw [s.preimage_openOuter]; rfl

omit [CompactSpace Z] in
private theorem isNowhereDense_union (a b : Set Z) (h : IsNowhereDense a) (g : IsNowhereDense b) :
    IsNowhereDense (a ∪ b) := by
  apply interior_eq_empty_iff_dense_compl.mpr; rw [closure_union, compl_union]
  exact Dense.inter_of_isOpen_left (interior_eq_empty_iff_dense_compl.mp h)
    (interior_eq_empty_iff_dense_compl.mp g) isClosed_closure.isOpen_compl

namespace NestedChart
variable (l : BoundaryProjection bX bZ) (r : BoundaryProjection bY bZ)
  (p : NestedChart bZ (multipleValues l.q) U c) {n : ℕ}

omit [CompactSpace Y] [CompactSpace Z] in
private theorem injOn_regular (r : BoundaryProjection bY bZ) {E : Set Z}
    (k : Disjoint E (multipleValues r.q)) :
    InjOn r.q (r.q ⁻¹' E) := by
  intro x u y v q; by_contra h
  exact disjoint_left.mp k (show r.q x ∈ E from u) ⟨x, y, rfl, q.symm, h⟩

omit [CompactSpace X] [CompactSpace Z] in

private theorem exists_boundary_homeo (v : Cell.IsCell n univ bX) (h : Cell.IsCell n univ bZ) :
    ∃ q : X ≃ₜ Z, (∀ x ∈ bX, q x = l.q x) ∧ (∀ x, q x ∈ bZ ↔ x ∈ bX) := by
  have m : l.q '' bX = bZ :=
    (congrArg (l.q '' ·) l.preimage_boundary.symm).trans (image_preimage_eq _ l.surj)
  let a := CompactGraph.ofContinuousOn v.compact_boundary l.q l.cont.continuousOn m
    ((injOn_regular l l.boundary_regular).mono (subset_of_eq l.preimage_boundary.symm))
  obtain ⟨f, k⟩ := v.extend h a
  let g := ((Homeomorph.Set.univ X).symm.trans f.map).trans (Homeomorph.Set.univ Z)
  have e (x) : f.rel x (g x) := f.rel_map ⟨x, mem_univ _⟩
  refine ⟨g, fun x u => ?_, fun x => (k.matches (e x)).symm⟩
  exact f.right_unique (e x) (k.maps (show a.rel x (l.q x) from CompactGraph.ofContinuousOn_rel.mpr
        ⟨u, rfl⟩))

omit [CompactSpace X] [CompactSpace Z] in
private theorem exists_embedding (k : Disjoint p.closedOuter (multipleValues r.q))
    (b : Cell.IsCell n univ bX)
    (h : Cell.IsCell n univ bZ) :
    ∃ i : X → Y, IsEmbedding i ∧ range i = r.q ⁻¹' p.closedOuter ∧
      (∀ x : X, r.q (i x) ∈ p.openOuter ↔ x ∉ bX) ∧
      ∀ x ∈ bX, p.compress (l.q x) = r.q (i x) := by
  let P := r.q ⁻¹' p.closedOuter
  let v :=
    CompactGraph.ofContinuousOn (show IsCompact P from (p.isClosed_outer.preimage r.cont).isCompact)
    r.q r.cont.continuousOn (image_preimage_eq p.closedOuter r.surj) (injOn_regular r k)
  obtain ⟨j, a, d⟩ := exists_boundary_homeo l b h
  let e := p.embed.toIsEmbedding.toHomeomorph.trans (Homeomorph.setCongr p.range_eq)
  let f := (j.trans e).trans v.symm.map
  let m := (Subtype.val : P → Y) ∘ f
  have W (x : X) : r.q (m x) = p.compress (j x) :=
    CompactGraph.ofContinuousOn_rel.mp (show v.rel _ _ from (v.symm.rel_map (e (j x)))) |>.2
  refine ⟨m, IsEmbedding.subtypeVal.comp f.isEmbedding, ?_, ?_, ?_⟩
  · rw [Set.range_comp, f.surjective.range_eq, image_univ, Subtype.range_coe]
  · intro x; rw [W, p.mem_openOuter_iff, d x]
  · rintro x u; rw [W, a x u]

omit [CompactSpace X] [CompactSpace Y] [CompactSpace Z] in
private theorem extend_projection {i : X → Y} (v : IsEmbedding i)
    (h : range i = r.q ⁻¹' p.closedOuter)
    (a : ∀ x, r.q (i x) ∈ p.openOuter ↔ x ∉ bX)
    (d : ∀ x ∈ bX, p.compress (l.q x) = r.q (i x)) :
    ∃ f : Y → Z, Continuous f ∧ (∀ x : X, f (i x) = p.compress (l.q x)) ∧
      ∀ y, r.q y ∉ p.openOuter → f y = r.q y := by
  classical
  let e := v.toHomeomorph
  let f (y : Y) := if t : y ∈ range i then p.compress (l.q (e.symm ⟨y, t⟩)) else r.q y
  have m (x : X) : f (i x) = p.compress (l.q x) := by
    unfold f; split
    · rw [show (⟨_, _⟩ : range i) = e x from rfl, e.symm_apply_apply]
    · exact False.elim ((by assumption : i x ∉ range i) (mem_range_self _))
  have s (y : Y) (t : r.q y ∉ p.openOuter) : f y = r.q y := by
    by_cases q : y ∈ range i
    · obtain ⟨b, rfl⟩ := q
      rw [m, d b]; by_contra e; exact t ((a b).mpr e)
    exact dite_eq_right q
  refine ⟨f, ?_, m, s⟩
  apply continuousOn_univ.mp
  rw [show (univ : Set Y) = range i ∪ r.q ⁻¹' p.openOuterᶜ from eq_comm.mp
    (eq_univ_of_forall (fun x => by
      by_cases c : r.q x ∈ p.openOuter; exact Or.inl (subset_of_eq h.symm (p.outer_subset_closed c)); exact Or.inr c))]
  refine ContinuousOn.union_of_isClosed ?_ (r.cont.continuousOn.congr (fun x b => s x b))
    ?_ (p.isOpen_outer.isClosed_compl.preimage r.cont)
  · apply continuousOn_iff_continuous_domRestrict.mpr
    refine (p.embed.continuous.comp (l.cont.comp e.symm.continuous)).congr (fun x => ?_)
    obtain ⟨y, rfl⟩ := e.surjective x
    rw [Function.comp_apply, Function.comp_apply, e.symm_apply_apply]; exact (m y).symm
  rw [h]; exact p.isClosed_outer.preimage r.cont

structure InsertedProjection where
  i : X → Y
  embed : IsEmbedding i
  range_eq : range i = r.q ⁻¹' p.closedOuter
  projection : BoundaryProjection bY bZ
  commutes (x : X) : projection.q (i x) = p.compress (l.q x)
  unchanged (y : Y) : r.q y ∉ p.openOuter → projection.q y = r.q y
  closedOuter_iff (y : Y) : projection.q y ∈ p.closedOuter ↔ r.q y ∈ p.closedOuter
  openOuter_iff (y : Y) : projection.q y ∈ p.openOuter ↔ r.q y ∈ p.openOuter
  multipleValues_subset : multipleValues projection.q ⊆ (multipleValues r.q) ∪ p.compress '' (multipleValues l.q)

omit [CompactSpace Z] in
theorem exists_insertedProjection (b : Cell.IsCell n univ bX) (c : Cell.IsCell n univ bZ)
    (u : Disjoint p.closedOuter (closure (multipleValues r.q)))
    (s : Disjoint p.closedOuter bZ) : Nonempty (InsertedProjection l r p) := by
  obtain ⟨i, h, d, a, f⟩ := p.exists_embedding l r (u.mono_right subset_closure) b c
  obtain ⟨R, C, Q, E⟩ := p.extend_projection l r h d a f
  have F (y : Y) : R y ∈ p.closedOuter ↔ r.q y ∈ p.closedOuter := by
    by_cases v : r.q y ∈ p.closedOuter
    · obtain ⟨x, k⟩ := subset_of_eq d.symm (show y ∈ r.q ⁻¹' p.closedOuter from v)
      rw [← k, Q]; exact iff_of_true (p.mem_closedOuter ..) (k.symm ▸ v)
    rw [E _ (notMem_subset p.outer_subset_closed v)]
  have H (y : Y) : R y ∈ p.openOuter ↔ r.q y ∈ p.openOuter := by
    by_cases v : r.q y ∈ p.closedOuter
    · obtain ⟨x, k⟩ := subset_of_eq d.symm (show y ∈ r.q ⁻¹' p.closedOuter from v)
      rw [← k, a, Q, p.mem_openOuter_iff, l.mem_boundary_iff]
    rw [E _ (notMem_subset p.outer_subset_closed v)]
  have split {x y : Y} (t : R x = R y) :
      (R x = r.q x ∧ R y = r.q y) ∨ ∃ a b, x = i a ∧ y = i b ∧ l.q a = l.q b := by
    by_cases v : R x ∈ p.closedOuter
    · right; obtain ⟨a, rfl⟩ := subset_of_eq d.symm ((F _).mp v)
      obtain ⟨b, rfl⟩ := subset_of_eq d.symm ((F _).mp (t ▸ v))
      rw [Q, Q] at t; exact ⟨a, b, rfl, rfl, p.embed.injective t⟩
    exact Or.inl ⟨E x (notMem_subset p.outer_subset_closed (mt (F x).mpr v)),
      E y (notMem_subset p.outer_subset_closed (mt (F y).mpr (t ▸ v)))⟩
  have here : multipleValues R ⊆ multipleValues r.q ∪ p.compress '' (multipleValues l.q) := by
    rintro z ⟨x,y,rfl,t,k⟩; rcases split t.symm with ⟨e,j⟩|⟨a,b,rfl,rfl,v⟩
    · exact Or.inl ⟨x, y, e.symm, j.symm.trans t, k⟩
    rw [Q]; exact Or.inr ⟨l.q a, ⟨a, b, rfl, v.symm, mt (congrArg i) k⟩, rfl⟩
  have L (x : Y) : R x ∈ bZ ↔ r.q x ∈ bZ := by
    by_cases v : r.q x ∈ p.closedOuter
    · exact iff_of_false (disjoint_left.mp s ((F x).mpr v)) (disjoint_left.mp s v)
    rw [E _ (notMem_subset p.outer_subset_closed v)]
  refine ⟨i, h, d, {
    q := R
    cont := C
    boundary_regular := ?_
    surj := ?_
    preimage_boundary := ?_
    nullFibers := ?_
    nowhereDense := IsNowhereDense.mono here (isNowhereDense_union _ _ r.nowhereDense
      (p.embed.toIsEmbedding.toIsInducing.isNowhereDense_image l.nowhereDense)) }, Q, E, F, H, here⟩
  · intro z; by_cases h : z ∈ p.closedOuter
    · obtain ⟨y, e⟩ := subset_of_eq p.range_eq.symm h
      obtain ⟨v, rfl⟩ := l.surj y
      exact ⟨i v, (Q v).trans e⟩
    obtain ⟨y, rfl⟩ := r.surj z; exact ⟨y, E _ (notMem_subset p.outer_subset_closed h)⟩
  · ext x; exact (L x).trans (r.mem_boundary_iff x)
  · apply disjoint_left.mpr; rintro z g h
    rcases here h with t|⟨t,v,e⟩
    · exact disjoint_left.mp r.boundary_regular g t
    exact disjoint_left.mp s (e ▸ p.mem_closedOuter t) g
  intro ε w
  obtain ⟨η, k, v⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous h.continuous) ε w
  refine Finite.subset (Finite.union (r.nullFibers ε w) ((l.nullFibers _ k).image p.compress)) ?_
  rintro z ⟨x, y, rfl, t, k⟩
  rcases split t.symm with ⟨e,j⟩|⟨a,b,rfl,rfl,z⟩
  · exact Or.inl ⟨x, y, e.symm, j.symm.trans t, k⟩
  rw [Q]; exact Or.inr ⟨l.q a, ⟨a, b, rfl, z.symm, le_of_not_gt (fun t => k.not_gt (v t))⟩, rfl⟩

end NestedChart

end

end OAI.Topology.Shrinking
