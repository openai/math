import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Topology.TietzeExtension
import OAI.Geometry.Skein.SeparatingCut.Phase
import OAI.Geometry.Skein.SeparatingCut.RelativeFilling
import OAI.Topology.LocalSections.FrameSystem

/-!
Decompose the sphere into two hemispheres to construct sections for circle-valued frames and for
frames valued in the kernel of the circle exponential.
-/

/-! ## Gluing simplicity -/

namespace OAI.Topology.LocalSections

open scoped _root_.Topology
open Function Set Filter
noncomputable section

variable {X G : Type} [TopologicalSpace X] [TopologicalSpace G]
  [CommGroup G] [IsTopologicalGroup G]
  {A B : Set X}

def Extends (A : Set X) (G : Type) [TopologicalSpace G] : Prop :=
  ∀ q : X → G, ContinuousOn q A → ∃ r, Continuous r ∧ EqOn q r A

/-- Always continuous within a closed set at a point outside it. -/
lemma continuousWithinAt_of_not_mem {Y : Type} [TopologicalSpace Y] {q : X → Y}
    (h : IsClosed A) {x : X} (a : x ∉ A) : ContinuousWithinAt q A x := by
  rw [ContinuousWithinAt, show 𝓝[A] x =
      ⊥ by rwa [← notMem_closure_iff_nhdsWithin_eq_bot, h.closure_eq]]
  exact tendsto_bot

theorem AllTrivial.union (a : IsClosed A) (b : IsClosed B)
    (h : AllTrivial A G) (k : AllTrivial B G) (g : Extends (A ∩ B) G) :
    AllTrivial (A ∪ B) G := by
  intro F
  obtain ⟨s, i⟩ := h (F.sub subset_union_left)
  obtain ⟨t, j⟩ := k (F.sub subset_union_right)
  have c : ContinuousOn (t / s) (A ∩ B) := by
    rintro x ⟨u, v⟩
    obtain ⟨p, q⟩ := F.cover x (.inl u)
    rw [← div_div_div_cancel_right t s p]
    exact ((j x v p q).mono inter_subset_right).div'
      ((i x u p q).mono inter_subset_left)
  obtain ⟨r, d, e⟩ := g _ c
  classical
  let z := A.piecewise (r*s) t
  have m (p : X → G) : EqOn (z/p) (r*(s/p)) A := fun x w => by
    simp [z, w, mul_div_assoc]
  have n (p : X → G) : EqOn (z/p) (t/p) B := by
    intro x y
    by_cases w : x ∈ A
    · have u : t x / s x = r x := e ⟨w, y⟩
      simp [z, w, ← u]
    simp [z, w]
  refine ⟨z, fun x _ p q => ContinuousWithinAt.union ?_ ?_⟩
  · by_cases w : x ∈ A
    · exact ((d.continuousAt.continuousWithinAt).mul (i x w p q)).congr (m p) (m p w)
    exact continuousWithinAt_of_not_mem a w
  · by_cases w : x ∈ B
    · exact (j x w p q).congr (n p) (n p w)
    exact continuousWithinAt_of_not_mem b w

end

end OAI.Topology.LocalSections

/-! ## Circle consequences -/

namespace OAI.Topology.LocalSections

open scoped _root_.Topology
open Function Set Filter
noncomputable section

open OAI.Geometry.Skein.SeparatingCut.Phases
variable {X : Type} [TopologicalSpace X] {R : Set X}

theorem AllTrivial.splits (h : AllTrivial R Circle) : CircleCocyclesSplit R := by
  intro U o i g j k
  let u := fun a x => g x a x
  have e (a b) : EqOn (u b/u a) (g a b) (R ∩ U a ∩ U b) := by
    rintro x ⟨⟨w, z⟩, y⟩
    have t : u a x * g a b x = u b x :=
      k x a b ⟨⟨⟨w, i x⟩, z⟩, y⟩
    change u b x / u a x = g a b x
    rw [← t, mul_comm, mul_div_cancel_right]
  let F : FrameSystem R Circle :=
    { isFrame := fun x p => ∃ a, p = u a ∧ x ∈ U a
      cover := fun x _ => ⟨_, x, rfl, i x⟩
      eventually_frame := by
        rintro x _ p ⟨a, rfl, y⟩
        exact eventually_nhdsWithin_of_eventually_nhds <|
          (eventually_mem_set.mpr ((o _).mem_nhds y)).mono fun _ z => ⟨a, rfl, z⟩
      transition := by
        rintro x z p q ⟨a, rfl, y⟩ ⟨b, rfl, w⟩
        have m : x ∈ R ∩ U b ∩ U a := ⟨⟨z, w⟩, y⟩
        rw [← continuousWithinAt_inter ((o _).mem_nhds w),
          ← continuousWithinAt_inter ((o _).mem_nhds y)]
        exact (j b a _ m).congr (e b a) (e b a m) }
  obtain ⟨p, t⟩ := h F
  refine ⟨fun a => p/u a, ?_, ?_⟩
  · exact fun a x m => (t _ m.1 _ ⟨a, rfl, m.2⟩).mono inter_subset_left
  · intro a b x m
    rw [div_div_div_cancel_left]
    exact (e a b m).symm

abbrev ExpKernel := Multiplicative ↥(Circle.expHom.ker)

instance : DiscreteTopology ExpKernel :=
  show DiscreteTopology ((Circle.exp) ⁻¹' {(1 : Circle)}) from
  (Circle.isCoveringMap_exp (1 : Circle)).discreteTopology_fiber

def ExpKernel.val (x : ExpKernel) : ℝ := x.toAdd.val

lemma ExpKernel.val_div (x y : ExpKernel) :
    ExpKernel.val (x/y) = ExpKernel.val x - ExpKernel.val y := rfl

lemma ExpKernel.exp_val (x : ExpKernel) : Circle.exp (ExpKernel.val x) = 1 := x.toAdd.2

lemma expKernel_cont {x : X} {p : X → ExpKernel} :
    ContinuousWithinAt p R x ↔ ContinuousWithinAt (ExpKernel.val ∘ p) R x :=
  Topology.IsInducing.continuousWithinAt_iff ⟨rfl⟩

theorem AllTrivial.logs (h : AllTrivial R ExpKernel) : HasCircleLogs R := by
  intro u c
  let t := fun z : Circle => (z : ℂ).arg
  let l := fun (p : X → ExpKernel) x => ExpKernel.val (p x) + t (u x)
  have ep (p : X → ExpKernel) (x : X) : Circle.exp (l p x) = u x := by
    simp [l, ExpKernel.exp_val, t]
  -- Local branch chosen globally by taking relative argument.
  have make (x) (z : x ∈ R) :
      ∃ p, ∀ᶠ y in 𝓝[R] x, ContinuousWithinAt (l p) R y := by
    let q := fun y => u y / u x
    have i (y) : Circle.exp (t (q y) + t (u x) - t (u y)) = 1 := by
      simp only [t, Circle.exp_add, Circle.exp_sub, Circle.exp_arg]
      simp [q]
    let p : X → ExpKernel := fun y =>
      Multiplicative.ofAdd ⟨_, i y⟩
    use p
    rw [show l p = fun y => t (q y)+t (u x) from funext fun y =>
      sub_add_cancel (t (q y)+t (u x)) _]
    let f := fun y => (q y : ℂ)
    have m : ContinuousOn f R :=
      continuous_subtype_val.comp_continuousOn (c.div' continuousOn_const)
    have e : f x ∈ Complex.slitPlane := by simp [f,q]
    filter_upwards [(m _ z).eventually (eventually_mem_set.mpr
      (Complex.isOpen_slitPlane.mem_nhds e)), self_mem_nhdsWithin] with y a b
    exact ((Complex.continuousAt_arg a).comp_continuousWithinAt (m y b)).add
      continuousWithinAt_const
  let F : FrameSystem R ExpKernel :=
    { isFrame := fun x p => ∀ᶠ y in 𝓝[R] x, ContinuousWithinAt (l p) R y
      cover := make
      eventually_frame := fun _ _ _ d => eventually_eventually_nhdsWithin.mpr d
      transition := fun _ i p q z y => by
        rw [expKernel_cont, show ExpKernel.val ∘ (p/q) = l p - l q by
          funext x
          simp [l, ExpKernel.val_div]]
        exact (z.self_of_nhdsWithin i).sub (y.self_of_nhdsWithin i) }
  obtain ⟨p, d⟩ := h F
  refine ⟨l p, fun x i => ?_, fun x _ => (ep _ _).symm⟩
  obtain ⟨q, y⟩ := F.cover x i
  have j := expKernel_cont.mp (d x i _ y)
  rw [show ExpKernel.val ∘ (p/q) = l p - l q by
    funext x
    simp [l, ExpKernel.val_div]] at j
  have a : ContinuousWithinAt (l q) R x := Eventually.self_of_nhdsWithin y i
  simpa using j.add a

lemma extends_expKernel (h : IsPreconnected R) : Extends R ExpKernel := by
  intro p d
  have m := (h.image _ d).subsingleton
  rcases eq_empty_or_nonempty R with (w|⟨x,y⟩)
  · exact ⟨1, continuous_const, by simp [w, EqOn]⟩
  exact ⟨fun _ => p x, continuous_const,
    fun _ g => m (mem_image_of_mem _ g) (mem_image_of_mem _ y)⟩

lemma extends_circle [NormalSpace X] (h : HasCircleLogs R) (a : IsClosed R) :
    Extends R Circle := by
  intro p d
  obtain ⟨q, b, k⟩ := h _ d
  obtain ⟨r, i⟩ := ContinuousMap.exists_restrict_eq a ⟨_, b.domRestrict⟩
  refine ⟨Circle.exp ∘ r, Circle.exp.continuous.comp r.continuous, fun x y => ?_⟩
  have e : r x = q x := DFunLike.congr_fun i ⟨x, y⟩
  rw [Function.comp_apply, e, k y];rfl

end

end OAI.Topology.LocalSections

/-! ## Removing a ball -/

namespace OAI.Topology.LocalSections

open scoped _root_.Topology
open Function Set Filter
noncomputable section

variable {X G : Type} [TopologicalSpace X] [TopologicalSpace G]
  [CommGroup G] [IsTopologicalGroup G]
  {A B : Set X}

/-- Intersection retracts a relative neighborhood in B. -/
structure Retraction (A B : Set X) where
  r : X → X
  fixes : EqOn r id (A ∩ B)
  near : ∀ x ∈ A ∩ B, ∀ᶠ y in 𝓝[B] x,
    r y ∈ A ∩ B ∧ Tendsto r (𝓝[B] y) (𝓝[A ∩ B] r y)

namespace FrameSystem

variable (F : FrameSystem A G) (B : Set X) (s : X → G)

private def CompatibleOnUnion (x : X) (p : X → G) : Prop :=
  ∀ᶠ y in 𝓝 x, (y ∈ A → ∀ q, F.isFrame y q → ContinuousWithinAt (p/q) A y) ∧
    (y ∈ B → ContinuousWithinAt (p/s) B y)

variable {B} (R : Retraction A B)

include R

private lemma exists_compatible
    (h : (F.sub (inter_subset_left : A ∩ B ⊆ A)).HasSection s)
    (x : X) (a : x ∈ A ∩ B) :
    ∃ p, F.CompatibleOnUnion B s x p := by
  classical
  obtain ⟨p, t⟩ := F.cover _ a.1
  let u := ((p/s) ∘ R.r) * s
  let v := A.piecewise p u
  have i : EqOn v p A := A.piecewise_eqOn _ _
  have j : EqOn (v / s) ((p/s) ∘ R.r) B := fun y b => by
    by_cases w : y ∈ A
    · simp [show R.r y = y from R.fixes ⟨w, b⟩, i w]
    simp [v, w, u]
  have k : ∀ᶠ y in 𝓝[A] x, ∀ q, F.isFrame y q → ContinuousWithinAt (v/q) A y := by
    filter_upwards [F.eventually_frame _ a.1 p t, self_mem_nhdsWithin] with y d e
    intro q f
    have m : EqOn (v/q) (p/q) A := fun y g => by simp [i g]
    exact (F.transition _ e _ _ d f).congr m (m e)
  have rn := R.near _ a
  have w : Tendsto R.r (𝓝[B] x) (𝓝[A ∩ B] x) := by
    nth_rw 2 [← show R.r x = x from R.fixes a]
    exact (rn.self_of_nhdsWithin a.2).2
  have l : ∀ᶠ y in 𝓝[B] x, ContinuousWithinAt (v/s) B y := by
    filter_upwards [rn,
      (w.mono_right (nhdsWithin_mono x inter_subset_left)).eventually
        (F.eventually_frame _ a.1 p t),
      self_mem_nhdsWithin] with y d e m
    have q := (h _ d.1 p e).inv
    rw [inv_div] at q
    exact ContinuousWithinAt.congr (show ContinuousWithinAt ((p/s) ∘ R.r) B y from
      Tendsto.comp q d.2) j (j m)
  exact ⟨v, (eventually_nhdsWithin_iff.mp k).and (eventually_nhdsWithin_iff.mp l)⟩

private def extendFrames (h : (F.sub (inter_subset_left : A ∩ B ⊆ A)).HasSection s)
    (a : IsClosed A) (b : IsClosed B) : FrameSystem (A ∪ B) G where
  isFrame := F.CompatibleOnUnion B s
  cover x _ := by
    by_cases w : x ∈ A
    · by_cases d : x ∈ B
      · exact F.exists_compatible _ R h _ ⟨w, d⟩
      obtain ⟨p, q⟩ := F.cover x w
      refine ⟨p, ?_⟩
      filter_upwards [eventually_nhdsWithin_iff.mp (F.eventually_frame _ w _ q),
        b.isOpen_compl.mem_nhds d] with y k l
      exact ⟨fun t _ => F.transition _ t _ _ (k t), fun j => (l j).elim⟩
    refine ⟨s, ?_⟩
    rw [CompatibleOnUnion, div_self']
    exact (eventually_mem_set.mpr (a.isOpen_compl.mem_nhds w)).mono fun _ i =>
      ⟨fun k => (i k).elim, fun _ => continuousWithinAt_const⟩
  eventually_frame _ _ _ d := (eventually_eventually_nhds.mpr d).filter_mono nhdsWithin_le_nhds
  transition x _ p q z y := by
    have g := Eventually.self_of_nhds z
    have l := Eventually.self_of_nhds y
    refine ContinuousWithinAt.union ?_ ?_
    · by_cases t : x ∈ A
      · obtain ⟨v, m⟩ := F.cover _ t
        rw [← div_div_div_cancel_right p q v]
        exact (g.1 t _ m).div' (l.1 t _ m)
      exact continuousWithinAt_of_not_mem a t
    · by_cases t : x ∈ B
      · rw [← div_div_div_cancel_right p q s]
        exact (g.2 t).div' (l.2 t)
      exact continuousWithinAt_of_not_mem b t

end FrameSystem

/-- Pull simplicity back across capping. -/
theorem AllTrivial.remove (a : IsClosed A) (b : IsClosed B) (r : Retraction A B)
    (h : AllTrivial (A ∪ B) G) (k : AllTrivial (A ∩ B) G) :
    AllTrivial A G := by
  intro F
  obtain ⟨s, j⟩ := k (F.sub inter_subset_left)
  let U := F.extendFrames s r j a b
  obtain ⟨p, t⟩ := h U
  refine ⟨p, fun x d q e => ?_⟩
  obtain ⟨w, y⟩ := U.cover x (.inl d)
  rw [← div_mul_div_cancel p w q]
  exact ((t _ (.inl d) w y).mono subset_union_left).mul
    ((Eventually.self_of_nhds (show F.CompatibleOnUnion B s x w from y)).1 d _ e)

end

end OAI.Topology.LocalSections

namespace OAI.Topology.LocalSections

open scoped _root_.Topology
open Function Set Filter
noncomputable section

open Module Submodule NormedSpace Metric

variable {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {a : E}
  [TopologicalSpace G] [CommGroup G] [IsTopologicalGroup G]

private def hemisphere (a : E) :=
  sphere (0:E) 1 ∩ {x | 0 ≤ inner ℝ a x}

omit [FiniteDimensional ℝ E] in
private lemma hemisphere_closed : IsClosed (hemisphere a) :=
  isClosed_sphere.inter (isClosed_le continuous_const
    (continuous_const.inner continuous_id))

private lemma hemisphere_allTrivial (h : ‖a‖ = 1) :
    AllTrivial (hemisphere a) G := by
  let A := hemisphere a
  intro F
  -- Rotate/retract x toward a along normalized chord.
  let p := fun z : E × ℝ => max 0 (min z.2 1)
  let e := fun z => p z • a + (1 - p z) • z.1
  let B : Set (E × ℝ) := A ×ˢ univ
  have ht (z) : 0 ≤ p z ∧ p z ≤ 1 :=
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  have i (z) (g : z ∈ B) : p z ≤ inner ℝ a (e z) := by
    rw [show e z = p z • a + (1 - p z) • z.1 from rfl, inner_add_right, inner_smul_right,
        inner_smul_right,
      real_inner_self_eq_norm_sq, h, one_pow, mul_one]
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (ht z).2) g.1.2)
  have j (z) (g : z ∈ B) : e z ≠ 0 := by
    intro u
    have b := i z g
    rw [u, inner_zero_right] at b
    rw [show e z = p z • a + (1 - p z) • z.1 from rfl, le_antisymm b (ht z).1,
      zero_smul, sub_zero, one_smul, zero_add] at u
    exact @ne_zero_of_mem_unit_sphere E _ ⟨z.1, g.1.1⟩ u
  let H := NormedSpace.normalize ∘ e
  have w : MapsTo H B A := by
    intro z g
    refine ⟨mem_sphere_zero_iff_norm.mpr (norm_normalize (j z g)), ?_⟩
    change 0 ≤ inner ℝ a (‖e z‖⁻¹ • e z)
    rw [inner_smul_right]
    exact mul_nonneg (by positivity) ((ht z).1.trans (i z g))
  have ce : Continuous e := by unfold e p; fun_prop
  have c : ContinuousOn H B :=
    (ce.norm.continuousOn.inv₀ fun _ g => norm_ne_zero_iff.mpr (j _ g)).smul
      ce.continuousOn
  have k : IsCompact A :=
    (isCompact_sphere 0 _).of_isClosed_subset hemisphere_closed inter_subset_left
  have d : F.TrivialAlong (fun x => H (x, 1)) A :=
    (F.trivialAlong_const a).congr (fun _ _ => by
      simp [H, e, p, normalize_eq_self_of_norm_eq_one h])
  refine FrameSystem.trivialAlong_id F |>.mp
    ((F.along_homotopy c w k (r := 1) (s := 0) d).congr ?_)
  intro x i
  simp [H, e, p, normalize_eq_self_of_norm_eq_one
    (mem_sphere_zero_iff_norm.mp i.1)]

private def subsphere (P : Submodule ℝ E) := sphere (0 : E) 1 ∩ (P : Set E)

omit [FiniteDimensional ℝ E] in
private lemma hemisphere_inter : hemisphere a ∩ hemisphere (-a) = subsphere (ℝ ∙ a)ᗮ := by
  ext x
  simp only [subsphere, hemisphere, mem_inter_iff, mem_ofPred, SetLike.mem_coe,
    mem_orthogonal_singleton_iff_inner_right, inner_neg_left, neg_nonneg]
  exact ⟨fun ⟨⟨h, e⟩, _, w⟩ => ⟨h, le_antisymm w e⟩,
    fun ⟨h, e⟩ => ⟨⟨h, e.ge⟩, h, e.le⟩⟩

omit [FiniteDimensional ℝ E] in
private lemma hemisphere_union : hemisphere a ∪ hemisphere (-a) = sphere (0 : E) 1 := by
  apply Subset.antisymm (union_subset inter_subset_left inter_subset_left)
  intro x i
  rcases le_total 0 (inner ℝ a x) with j|j
  · exact .inl ⟨i, j⟩
  exact .inr ⟨i, show 0 ≤ inner ℝ (-a) x by rw [inner_neg_left];exact neg_nonneg.mpr j⟩

private lemma trivial_sphere_of_equator (h : ‖a‖ = 1)
    (j : Extends (subsphere (ℝ ∙ a)ᗮ) G) :
    AllTrivial (sphere (0 : E) 1) G := by
  rw [← hemisphere_union (a := a)]
  exact (hemisphere_allTrivial h).union hemisphere_closed hemisphere_closed
    (hemisphere_allTrivial ((norm_neg _).trans h)) ((hemisphere_inter (a := a)).symm ▸ j)

private lemma pole {n} (h : n + 1 ≤ finrank ℝ E) :
    ∃ a : E, ‖a‖ = 1 ∧ n ≤ finrank ℝ (ℝ ∙ a)ᗮ := by
  let := nontrivial_of_finrank_pos (show 0 < finrank ℝ E by omega)
  obtain ⟨b, g⟩ := exists_ne (0 : E)
  let a := NormedSpace.normalize b
  have k : a ≠ 0 := mt (NormedSpace.normalize_eq_zero_iff _).mp g
  have m := (ℝ ∙ a).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton k] at m
  refine ⟨a, norm_normalize g, ?_⟩
  omega

theorem sphere_expKernel (h : 3 ≤ finrank ℝ E) :
    AllTrivial (Metric.sphere (0 : E) 1) ExpKernel := by
  obtain ⟨a, d, j⟩ := pole (n := 2) h
  refine trivial_sphere_of_equator d (extends_expKernel ?_)
  let P := (ℝ ∙ a)ᗮ
  have i := isPreconnected_sphere (one_lt_rank_of_one_lt_finrank j) 0 1
  rw [show subsphere P = Subtype.val '' sphere (0 : P) 1 by
    ext x
    constructor
    · rintro ⟨u, t⟩
      exact ⟨⟨x, t⟩, mem_sphere_zero_iff_norm.mpr (mem_sphere_zero_iff_norm.mp u), rfl⟩
    · rintro ⟨x, g, rfl⟩
      exact ⟨mem_sphere_zero_iff_norm.mpr (mem_sphere_zero_iff_norm.mp g), x.2⟩]
  exact i.image _ continuous_subtype_val.continuousOn

theorem sphere_circle (h : 4 ≤ finrank ℝ E) :
    AllTrivial (Metric.sphere (0 : E) 1) Circle := by
  obtain ⟨a, d, j⟩ := pole (n := 3) h
  let P := (ℝ ∙ a)ᗮ
  have e {x} (y : x ∈ subsphere P) : P.orthogonalProjectionOnto x = (⟨x, y.2⟩ : P) :=
    orthogonalProjectionOnto_mem_subspace_eq_self ⟨x, y.2⟩
  have q : AllTrivial (subsphere P) ExpKernel := by
    refine (sphere_expKernel j).of_retract continuous_subtype_val.continuousOn
      (fun x g => ?_) P.orthogonalProjectionOnto.continuous.continuousOn ?_ ?_
    · exact ⟨mem_sphere_zero_iff_norm.mpr (mem_sphere_zero_iff_norm.mp g), x.2⟩
    · intro x b
      rw [e b]
      exact mem_sphere_zero_iff_norm.mpr (mem_sphere_zero_iff_norm.mp b.1)
    · intro x b
      simp [e b]
  refine trivial_sphere_of_equator d (extends_circle q.logs ?_)
  rw [← hemisphere_inter]
  exact hemisphere_closed.inter hemisphere_closed

end

end OAI.Topology.LocalSections

/-! ## Passing simplicity to the punctured ambient -/

namespace OAI.Topology.LocalSections

open scoped _root_.Topology
open Function Set Filter
noncomputable section

open OAI.Geometry.Manifold.PartialDiffeomorph
open OAI.Geometry.Skein OAI.Geometry.Skein.SeparatingCut
variable {S : Ambient} {G : Type} [TopologicalSpace G] [CommGroup G] [IsTopologicalGroup G]

section
variable (B : Geometry.Skein.EmbeddedBall S.orientation) {A : Set S.X}

private def ballRetraction (i : A ∩ B.body = B.boundary) : Retraction A B.body where
  r y := B.chart (NormedSpace.normalize (B.chart.symm y))
  fixes := by
    rw [i]
    rintro _ ⟨x, a, rfl⟩
    have t := mem_sphere_zero_iff_norm.mp a
    simp only [id,
      B.chart.symm_apply_apply (B.disk_subset_source (Metric.sphere_subset_closedBall a)),
      NormedSpace.normalize_eq_self_of_norm_eq_one t]
  near := by
    rw [i]
    let N := NormedSpace.normalize (V := Geometry.Skein.AmbientSpace) ∘ B.chart.symm
    let U := B.chart.target ∩ B.chart.symm ⁻¹' ({0} : Set Geometry.Skein.AmbientSpace)ᶜ
    have o : IsOpen U :=
      (B.chart.symm.continuousOn).isOpen_inter_preimage B.chart.open_target
        isClosed_singleton.isOpen_compl
    have j : B.boundary ⊆ U := by
      rintro _ ⟨x, a, rfl⟩
      have d := B.disk_subset_source (Metric.sphere_subset_closedBall a)
      exact ⟨B.chart.mem_target d, by simpa [d] using
        (@ne_zero_of_mem_unit_sphere Geometry.Skein.AmbientSpace _ ⟨x, a⟩)⟩
    have n : MapsTo N U (Geometry.Skein.unitSphere 4) := fun y d =>
      mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize d.2)
    have m : MapsTo (B.chart ∘ N) U B.boundary := fun y d =>
      mem_image_of_mem _ (n d)
    have w : ContinuousOn (fun y => B.chart.symm y) U :=
      B.chart.symm.continuousOn.mono inter_subset_left
    have c : ContinuousOn (B.chart ∘ N) U :=
      B.chart.continuousOn.comp
        ((w.norm.inv₀ fun _ b => norm_ne_zero_iff.mpr b.2).smul w)
        (n.mono_right (Metric.sphere_subset_closedBall.trans B.disk_subset_source))
    intro x h
    filter_upwards [mem_nhdsWithin_of_mem_nhds (o.mem_nhds (j h))] with y k
    exact ⟨m k, ((c _ k).tendsto_nhdsWithin m).mono_left (by
      rw [o.nhdsWithin_eq k]
      exact nhdsWithin_le_nhds)⟩

private lemma trivial_of_attach_ball (i : A ∩ B.body = B.boundary) (h : IsClosed A)
    (g : AllTrivial (A ∪ B.body) G) (j : AllTrivial (Geometry.Skein.unitSphere 4) G) :
    AllTrivial A G := by
  refine g.remove h B.body_closed (ballRetraction B i) ?_
  rw [i]
  have e := Metric.sphere_subset_closedBall.trans B.disk_subset_source
  refine j.of_retract (B.chart.continuousOn.mono e) (fun x d => mem_image_of_mem _ d)
    (B.chart.symm.continuousOn.mono (B.boundary_sub.trans B.body_sub_target)) ?_ ?_
  · rintro _ ⟨x, d, rfl⟩
    rwa [B.chart.symm_apply_apply (e d)]
  exact fun _ b => B.chart.apply_symm_apply (B.body_sub_target (B.boundary_sub b))

end

theorem AllTrivial.punctured (p : AllTrivial (univ : Set S.X) G)
    (q : AllTrivial (Geometry.Skein.unitSphere 4) G) (l : List (Slot S))
      (h : l.Pairwise Geometry.Skein.SeparatingCut.Slot.Apart) :
    AllTrivial (holes l)ᶜ G := by
  classical
  induction l with
  | nil => simpa
  | cons t l ih =>
    obtain ⟨d, e⟩ := List.pairwise_cons.mp h
    have a : t.port.body ⊆ (holes l)ᶜ := by
      intro x b k
      obtain ⟨s, g, u⟩ := (mem_holes l).mp k
      exact Set.disjoint_left.mp (d s g) b (s.port.inside_sub u)
    refine trivial_of_attach_ball t.port ?_ (holes_open _).isClosed_compl ?_ q
    · ext x
      rw [holes_cons, compl_union]
      refine ⟨?_, fun z => ⟨⟨fun k => Set.disjoint_left.mp t.port.inside_disj_boundary k z,
        a (t.port.boundary_sub z)⟩, t.port.boundary_sub z⟩⟩
      rw [t.port.body_eq]
      exact fun y => y.2.resolve_left y.1.1
    · rw [holes_cons, compl_union, show (t.port.insideᶜ ∩ (holes l)ᶜ ∪ t.port.body)
          = (holes l)ᶜ from ?_]
      · exact ih e
      exact Subset.antisymm (union_subset inter_subset_right a) (fun x y =>
        if z : x ∈ t.port.inside then .inr (t.port.inside_sub z) else .inl ⟨z, y⟩)

end

end OAI.Topology.LocalSections
