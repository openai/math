module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation.CutSplitting
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation.Extension

/-!
# Marking the weak tiling

*Arithmetic estimates* §C7 (6518), smooth triangulation.
Stellar subdivisions at arbitrary marks, independently of any gluings.
Get a weak tiling whose vertices are exactly the given set (after an
initial finite set of mandatory marks). In particular there are no
hanging vertices.

Uses MetricMesh.Patch. Related MetricMesh.Panel uses dyadic subdivisions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation

open Filter Set MetricMesh Topology
open scoped ContDiff

-- Same tiny calculation inside MeshCosts.PermutationBound.tie_null (local have), independently.
lemma weight_shift (z : ℂ) (a : ℝ) (x y : ℂ) (i : Fin 3) :
    wt (z + a • (x - y)) i = wt z i + a * (wt x i - wt y i) := by
  fin_cases i <;> simp [wt]
  ring

@[local fun_prop] lemma weight_smooth (i : Fin 3) :
    ContDiff ℝ ∞ (fun z => wt z i) := by
  fin_cases i
  · exact contDiff_const.sub (Complex.reCLM.contDiff.add Complex.imCLM.contDiff)
  · exact Complex.reCLM.contDiff
  · exact Complex.imCLM.contDiff

/-! Stellar subdivision at `x`: move one corner at a time. -/
namespace Ringlet

variable {x z : ℂ} {i j : Fin 3}

def move (x : ℂ) (i : Fin 3) (z : ℂ) :=
  z + wt z i • (x - corner i)

lemma move_corner (x : ℂ) (i j : Fin 3) :
    move x i (corner j) = if i = j then x else corner j := by
  by_cases e : j = i
  · subst j; simp [move]
  · simp [move, e, Ne.symm e]

lemma same (x z : ℂ) (i) :
    wt (move x i z) i = wt z i * wt x i := by
  rw [move, weight_shift, wt_corner, ite_eq_left rfl]
  ring

lemma other (x z : ℂ) (ne : i ≠ j) :
    wt (move x i z) j = wt z j + wt z i * wt x j := by
  rw [move, weight_shift, wt_corner, ite_eq_right ne, sub_zero]

lemma maps (hx : x ∈ patch) (i) : MapsTo (move x i) patch patch := by
  intro z hz
  refine mem_patch_iff.mpr fun j => ?_
  by_cases e : i = j
  · rw [e, same]; exact mul_nonneg (wt_nonneg hz _) (wt_nonneg hx _)
  · rw [other _ _ e]
    exact add_nonneg (wt_nonneg hz _) (mul_nonneg (wt_nonneg hz _) (wt_nonneg hx _))

lemma sturdy (hi : 0 < wt x i) : Sturdy patch (move x i) := by
  let g := fun y => y - (wt y i / wt x i) • (x - corner i)
  have l : Function.LeftInverse g (move x i) := by
    intro z
    unfold g
    rw [same, mul_div_cancel_right₀ _ hi.ne', move, add_sub_cancel_right]
  have f : ContDiff ℝ ∞ (move x i) := by unfold move; fun_prop
  have r : ContDiff ℝ ∞ g := by unfold g; fun_prop
  exact ⟨fun _ => Sound.of_left f.contDiffAt r.contDiffAt (Eventually.of_forall l),
    l.injective.injOn⟩

lemma maps_interior (hx : x ∈ patch) (hi : 0 < wt x i) :
    MapsTo (move x i) (interior patch) (interior patch) := by
  intro z hz
  have w := mem_interior_patch_iff.mp hz
  refine mem_interior_patch_iff.mpr fun j => ?_
  by_cases e : i = j
  · subst j
    rw [same]
    exact mul_pos (w _) hi
  · rw [other _ _ e]
    exact add_pos_of_pos_of_nonneg (w _) (mul_nonneg (w _).le (wt_nonneg hx _))

lemma vertex (hx : x ∈ patch) (hi : 0 < wt x i)
    (hz : z ∈ patch) (hv : move x i z = corner j) : z ∈ range corner := by
  by_cases e : i = j
  · subst j
    have a := same x z i
    rw [hv, wt_corner, ite_eq_left rfl] at a
    have b : 1 ≤ wt z i :=
      a.trans_le (mul_le_of_le_one_right (wt_nonneg hz _) (wt_le_one hx _))
    exact ⟨i, ((eq_corner_iff hz).mpr (le_antisymm (wt_le_one hz _) b)).symm⟩
  · exact ⟨j, (sturdy hi).inj (corner_mem _) hz (by rw [hv, move_corner, ite_eq_right e])⟩

lemma ratio (hi : 0 < wt x i) (hj : 0 < wt x j) (ne : i ≠ j)
    (hz : z ∈ interior patch) :
    wt (move x i z) i / wt x i < wt (move x i z) j / wt x j := by
  rw [same, other _ _ ne, mul_div_cancel_right₀ _ hi.ne']
  exact (lt_div_iff₀ hj).mpr (lt_add_of_pos_left _ (mem_interior_patch_iff.mp hz j))

lemma cover (hx : x ∈ patch) {y} (hy : y ∈ patch) :
    ∃ i, 0 < wt x i ∧ y ∈ move x i '' patch := by
  have : {i | 0 < wt x i}.Nonempty := by
    by_contra hn
    have : ∑ i, wt x i ≤ 0 := Finset.sum_nonpos (fun i _ => le_of_not_gt fun h => hn ⟨i, h⟩)
    rw [wt_sum] at this
    exact not_le_of_gt zero_lt_one this
  obtain ⟨i, (hi : 0 < wt x i), hmin⟩ :=
    Set.exists_min_image _ (fun i => wt y i / wt x i) (toFinite _) this
  let a := wt y i / wt x i
  have ay : a * wt x i = wt y i := div_mul_cancel₀ _ hi.ne'
  let z := y + a • (corner i - x)
  have wi : wt z i = a := by
    rw [weight_shift, wt_corner, ite_eq_left rfl, mul_sub, ay, mul_one]
    abel
  refine ⟨i, hi, z, mem_patch_iff.mpr (fun j => ?_), ?_⟩
  · by_cases e : i = j
    · subst j; rw [wi]; exact div_nonneg (wt_nonneg hy _) hi.le
    rw [weight_shift, wt_corner, ite_eq_right e, mul_sub, mul_zero]
    have h : a * wt x j ≤ wt y j := by
      rcases (wt_nonneg hx j).eq_or_lt with h|h
      · rw [← h, mul_zero]; exact wt_nonneg hy _
      exact (le_div_iff₀ h).mp (hmin j h)
    linarith
  · rw [move, wi]
    unfold z
    module

end Ringlet

variable {S T ι : Type} [TopologicalSpace S]
  {c : Coordinates S} {π : T → S} {A B : Set T} {p : ℂ → T}

lemma Block.inj (h : Block c π p) : InjOn p patch :=
  fun _ hz _ hw e => (Brick.inj h hz hw (congrArg π e))

lemma Block.comp (h : Block c π p) {g : ℂ → ℂ} (r : Sturdy patch g)
    (m : MapsTo g patch patch) : Block c π (p ∘ g) :=
  Brick.comp h r m

structure Painted (c : Coordinates S) (π : T → S) (A B : Set T) (p : ℂ → T) : Prop where
  block : Block c π p
  vertex (i) : p (corner i) ∈ A
  hit {z} : z ∈ patch → p z ∈ B → z ∈ range corner

variable [TopologicalSpace T]

open Ringlet in
lemma Painted.add_mark (h : Painted c π A B p) (ct : ContinuousOn p patch) {y}
    (hy : y ∈ A) :
    Tileable (Painted c π A (insert y B)) (p '' interior patch) := by
  by_cases hm : y ∈ p '' patch
  swap
  · refine Tileable.single ⟨h.block, h.vertex, ?_⟩ ct (mapsTo_image _ _)
      (image_mono interior_subset)
    rintro z hz (e|b)
    · exact (hm ⟨_, hz, e⟩).elim
    exact h.hit hz b
  obtain ⟨x,hx,rfl⟩ := hm
  let P (g : ℂ → ℂ) := Painted c π A (insert (p x) B) (p ∘ g)
  refine Tileable.image (P := P) ?_ (by rwa [closure_interior_patch])
    (h.block.inj.mono interior_subset) (fun _ b _ => b)
  refine ⟨{i | 0 < wt x i}, inferInstance, fun i => move x i.val, ?_,
    fun i => (sturdy i.property).continuous, fun i => maps_interior hx i.property, ?_, ?_⟩
  · rintro ⟨i, hi⟩
    change 0 < wt x i at hi
    refine ⟨h.block.comp (sturdy hi) (maps hx i), fun j => ?_, ?_⟩
    · rw [Function.comp_apply, move_corner]
      split
      exacts [hy, h.vertex j]
    · rintro z hz (e|b)
      · have m := h.block.inj (maps hx i hz) hx e
        refine ⟨i, (sturdy hi).inj (corner_mem _) hz ?_⟩
        rw [move_corner, m, ite_eq_left rfl]
      · obtain ⟨j,e⟩ := h.hit (maps hx i hz) b
        exact Ringlet.vertex hx hi hz e.symm
  · intro i j ne
    refine disjoint_left.mpr ?_
    rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,e⟩
    have n : i.val ≠ j.val := fun e => ne (Subtype.ext e)
    exact lt_asymm (ratio i.property j.property n hz)
      (e ▸ ratio j.property i.property (Ne.symm n) hw)
  · intro z hz
    obtain ⟨i,hi,hz'⟩ := cover hx (interior_subset hz)
    exact ⟨⟨i,hi⟩, hz'⟩

lemma Tiling.improve [Finite ι] [T2Space T] {P Q : (ℂ → T) → Prop}
    {t : ι → ℂ → T} {s : Set T} (h : Tiling P s t)
    (improve : ∀ i, Tileable Q (t i '' interior patch)) :
    Tileable Q s := by
  refine (Tileable.iUnion h.apart improve).dense
    (iUnion_subset fun i => (h.maps i).image_subset) ?_
  intro x hx
  obtain ⟨i, z, hz, rfl⟩ := h.cover hx
  exact ((mapsTo_image (t i) (interior patch)).mono_right
    (subset_iUnion (fun i => t i '' interior patch) i)).closure_of_continuousOn
      (by rw [closure_interior_patch]; exact h.continuous i)
      (by rwa [closure_interior_patch])

lemma Piece.painted [T2Space S] {U} (hp : Piece U π) (hc : Cutting c U) :
    ∃ A₀ : Set T, A₀.Finite ∧ ∀ A, A₀ ⊆ A → A.Finite →
      Tileable (Painted c π A A) (π ⁻¹' U) := by
  have := hp.hausdorff
  obtain ⟨I, f, t, ht⟩ := hp.tileable hc
  let v (e : Edge I) := t e.1 (corner e.2)
  refine ⟨range v, finite_range _, fun A sub hA => ?_⟩
  suffices ∀ B ⊆ A, B.Finite → Tileable (Painted c π A B) (π ⁻¹' U) from
    this A subset_rfl hA
  intro B ba hB
  induction B, hB using Set.Finite.induction_on with
  | empty =>
    exact ⟨I, f, t, { ht with
      good := fun i => ⟨ht.good i, fun j => sub ⟨⟨i,j⟩, rfl⟩, fun _ h => h.elim⟩ }⟩
  | @insert y B _ _ ih =>
    obtain ⟨hy, ba⟩ := insert_subset_iff.mp ba
    obtain ⟨_, _, _, h⟩ := ih ba
    exact h.improve fun i => (h.good i).add_mark (h.continuous i) hy

/-! Make all tile signs positive (related: MeshCosts.SwivelProof). -/

structure SmoothFaceParam (c : Coordinates S) (π : T → S) (A : Set T) (p : ℂ → T) : Prop
    extends Painted c π A A p where
  model {a z} : z ∈ patch → π (p z) ∈ c.src a →
    ∃ g, Signed 1 g z ∧ c.read a ∘ π ∘ p =ᶠ[𝓝[patch] z] g

lemma Sturdy.choice_sign {f} (r : Sturdy patch f) :
    (∀ z ∈ patch, Signed 1 f z) ∨ (∀ z ∈ patch, Signed (-1) f z) := by
  let d (z : ℂ) := (fderiv ℝ f z).det
  have ct : ContinuousOn d patch := fun z hz =>
    (ContinuousLinearMap.continuous_det.continuousAt.comp
      ((r.sound hz).smooth.continuousAt_fderiv (by simp))).continuousWithinAt
  have c := convex_patch.isPreconnected.image _ ct
  by_cases all : ∀ z ∈ patch, 0 < d z
  · exact .inl (fun z hz => ⟨(r.sound hz).smooth, by rw [one_mul]; exact all z hz⟩)
  · push Not at all
    obtain ⟨z,hz,h⟩ := all
    refine .inr (fun w hw => ⟨(r.sound hw).smooth, ?_⟩)
    suffices d w < 0 by simpa
    by_contra! h'
    obtain ⟨x,hx,e⟩ := c.ordConnected.out (mem_image_of_mem _ hz) (mem_image_of_mem _ hw)
      (show (0:ℝ) ∈ Icc _ _ from ⟨h,h'⟩)
    exact (r.sound hx).regular e

lemma Painted.gild (h : Painted c π A A p) (ct : ContinuousOn p patch)
    (cp : Continuous π) :
    Tileable (SmoothFaceParam c π A) (p '' interior patch) := by
  obtain ⟨a,m,f,e,r⟩ := h.block
  rcases r.choice_sign with g|g
  · exact Tileable.single
      ⟨h, fun hz hb => (g _ hz).read hz (cp.comp_continuousOn ct)
        e.eventuallyEq_nhdsWithin (m hz) hb⟩
      ct (mapsTo_image _ _) (image_mono interior_subset)
  have mi : MapsTo mirror (interior patch) (interior patch) := fun _ => mirror_interior
  have mp : MapsTo mirror patch patch := by
    simpa [closure_interior_patch] using mi.closure mirror.continuous
  have v : MapsTo mirror (range corner) (range corner) := by
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact ⟨0, (map_zero mirror).symm⟩
    · exact ⟨2, by simp [mirror, corner]⟩
    · exact ⟨1, by simp [mirror, corner]⟩
  have inv (z) : mirror (mirror z) = z := mirror_square z
  have c' := ct.comp mirror.continuous.continuousOn mp
  refine Tileable.single
    ⟨⟨h.block.comp (.cle mirror) mp, ?_, ?_⟩, ?_⟩
    c' ((mapsTo_image _ _).comp mi) ?_
  · intro i
    obtain ⟨j,hj⟩ := v (mem_range_self i)
    rw [Function.comp_apply, ← hj]; exact h.vertex j
  · intro z hz hA
    exact inv z ▸ v (h.hit (mp hz) hA)
  · intro b z hz hb
    have neg : Signed (-1) mirror z :=
      ⟨mirror.contDiff.contDiffAt, by rw [mirror.hasFDerivAt.fderiv, mirror_det]; norm_num⟩
    have pos : Signed 1 (f ∘ mirror) z := by simpa using (g _ (mp hz)).comp neg
    exact pos.read hz (cp.comp_continuousOn c') (e.comp_right mp).eventuallyEq_nhdsWithin
      (m (mp hz)) hb
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨_, mp (interior_subset hz), congrArg p (inv z)⟩

lemma Piece.gilded [T2Space S] {U} (hp : Piece U π) (hc : Cutting c U) :
    ∃ A₀ : Set T, A₀.Finite ∧ ∀ A, A₀ ⊆ A → A.Finite →
      Tileable (SmoothFaceParam c π A) (π ⁻¹' U) := by
  have := hp.hausdorff
  obtain ⟨A₀,hA,g⟩ := hp.painted hc
  refine ⟨A₀,hA, fun A' sub f => ?_⟩
  obtain ⟨_, _, _, h⟩ := g A' sub f
  exact h.improve fun i => (h.good i).gild (h.continuous i) hp.continuous

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation
