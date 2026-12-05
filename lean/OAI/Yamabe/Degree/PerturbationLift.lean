module

public import OAI.Yamabe.Degree.Transfer
public import OAI.Yamabe.Gauge.ExactCone
public import OAI.Yamabe.Degree.Linearization
import Mathlib.Analysis.Calculus.ContDiff.Operations

namespace OAI

/-!
# Lifting a perturbation along a quasi-isomorphism

Starting with equations `f` and `g` compared by `F` and `A` with
`g∘F = A·f`, we're given an arbitrary perturbation of `g` and want
a compatible perturbation of both `f` and `F`. As the linearized
comparison is a quasi-isomorphism, the cone splits; thus we can
near the isolated solution set choose smooth equivariant directions in which
to correct `f` and `F`, so as to maintain commutation.

But since we need globally equivariant data, we want a definite
procedure for solving for the correction. We use Newton iteration
started at zero, and zero output in case the iteration does
not converge. Near the isolated solution set it does converge, giving a smooth
correction as desired.
-/

set_option autoImplicit false

open Filter Set Function Topology
open scoped ContDiff
public noncomputable section

namespace Yamabe.Degree.Naturality.PerturbationLift

/-!
A canonical implicit-function construction, equivariant under any linear changes of variables.
No uniform choice of norm is needed, not even at different points of a compact zero-set.
-/

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private def run (f : Z → Z) : ℕ → Z :=
  fun n => (fun z => z - f z)^[n] 0

omit [NormedSpace ℝ Z] in
private theorem run_succ (f : Z → Z) (n : ℕ) :
    run f (n+1) = run f n - f (run f n) := by rw [run, iterate_succ_apply']; rfl

/-- Newton iteration with constant identity preconditioner, initial point zero.
On non-convergence it returns zero. -/
def newton (f : Z → Z) : Z := by
  classical
  exact if h : ∃ z, Tendsto (run f) atTop (𝓝 z) then h.choose else 0

omit [NormedSpace ℝ Z] in
private theorem newton_eq {f : Z → Z} {z : Z} (h : Tendsto (run f) atTop (𝓝 z)) :
    newton f = z := by
  have he : ∃ z, Tendsto (run f) atTop (𝓝 z) := ⟨z, h⟩
  rw [newton, dite_eq_left he]
  exact tendsto_nhds_unique he.choose_spec h

omit [NormedSpace ℝ Z] in
theorem newton_zero {f : Z → Z} (h : f 0 = 0) : newton f = 0 := by
  have (n : ℕ) : run f n = 0 := by induction n with
  | zero => rfl
  | succ n ih => rw [run_succ, ih, h, sub_self]

  apply newton_eq
  rw [show run f = fun _ => 0 from funext this]
  exact tendsto_const_nhds

theorem newton_naturality (e : Z ≃L[ℝ] Z) {f g : Z → Z} (h : ∀ z, g (e z) = e (f z)) :
    newton g = e (newton f) := by
  have E : run g = e ∘ run f := by
    ext n
    simp only [comp_apply]
    induction n with
    | zero => change 0 = e 0; rw [map_zero]
    | succ n ih => rw [run_succ, run_succ, ih, map_sub, h]
  by_cases hx : ∃ z, Tendsto (run f) atTop (𝓝 z)
  · obtain ⟨z,hz⟩ := hx
    rw [newton_eq hz]
    apply newton_eq
    rw [E]
    exact (e.continuous.continuousAt.tendsto).comp hz
  have hy : ¬ ∃ z, Tendsto (run g) atTop (𝓝 z) := by
    rw [E]
    rintro ⟨z,hz⟩
    apply hx
    refine ⟨e.symm z, ?_⟩
    simpa [← Function.comp_assoc] using
      (e.symm.continuous.continuousAt.tendsto).comp hz
  rw [newton, dite_eq_right hy, newton, dite_eq_right hx, map_zero]

/-! A flexible smooth inverse theorem with neighborhood differentiability. -/
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem cd_of_root [CompleteSpace X] [CompleteSpace Y] [CompleteSpace Z]
    {F : X × Z → Y} {r : X → Z} {x : X}
    (hF : ContDiffAt ℝ ∞ F (x, r x))
    (hi : (fderiv ℝ F (x, r x) ∘L .inr ℝ X Z).IsInvertible)
    (hr : ContinuousAt r x) (he : ∀ᶠ y in 𝓝 x, F (y, r y) = F (x,r x)) :
    ContDiffAt ℝ ∞ r x := by
  have hz : ∞ ≠ (0:ℕ∞ω) := by decide
  apply (hF.contDiffAt_implicitFunction hz hi).congr_of_eventuallyEq
  filter_upwards [(tendsto_id.prodMk_nhds hr).eventually
    (hF.eventually_apply_eq_iff_implicitFunction hz hi), he] with y hy he
  exact (hy.mp he).symm

theorem implicit [CompleteSpace X] [CompleteSpace Y] [CompleteSpace Z]
    {F : X × Z → Y} {x : X} {z : Z}
    (hF : ∀ᶠ v in 𝓝 (x,z), ContDiffAt ℝ ∞ F v)
    (hi : Bijective (fderiv ℝ (fun w => F (x,w)) z)) :
    ∃ r : X → Z, r x = z ∧
      (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ r y) ∧
      (∀ᶠ y in 𝓝 x, F (y, r y) = F (x,z)) ∧
      ∀ᶠ w in 𝓝 (x,z), F w = F (x,z) → w.2 = r w.1 := by
  have hz : ∞ ≠ (0:ℕ∞ω) := by decide
  have hc := hF.self_of_nhds
  let D (v) := fderiv ℝ F v ∘L .inr ℝ X Z
  have hD : ContinuousAt D (x,z) :=
    (hc.continuousAt_fderiv hz).clm_comp continuousAt_const
  have d : HasFDerivAt (fun w => F (x,w)) (D (x,z)) z := by
    have hw : HasFDerivAt (fun w => (x,w)) (.inr ℝ X Z) z :=
      (hasFDerivAt_const x z).prodMk (hasFDerivAt_id z)
    exact (hc.differentiableAt hz).hasFDerivAt.comp z hw
  rw [d.fderiv] at hi
  have hi' : (D (x,z)).IsInvertible :=
    ⟨.ofBijective (D (x,z)) (LinearMap.ker_eq_bot.mpr hi.1) (LinearMap.range_eq_top.mpr hi.2), rfl⟩
  let r := hc.implicitFunction hz hi'
  have hx : r x = z := hc.implicitFunction_apply_self hz hi'
  have he : ∀ᶠ y in 𝓝 x, F (y, r y) = F (x,z) :=
    hc.eventually_apply_implicitFunction hz hi'
  refine ⟨r, hx, ?_, he, ?_⟩
  · have hr : ContDiffAt ℝ 1 r x :=
      (hc.contDiffAt_implicitFunction hz hi').of_le (by simp)
    have h : Tendsto (fun y => (y,r y)) (𝓝 x) (𝓝 (x,z)) :=
      tendsto_id.prodMk_nhds (hx ▸ hr.continuousAt.tendsto)
    have hDi : ∀ᶠ w in 𝓝 (x,z), (D w).IsInvertible :=
      hD.tendsto.eventually (ContinuousLinearEquiv.isOpen.mem_nhds hi')
    filter_upwards [h.eventually hF, h.eventually hDi, hr.eventually (by decide),
      he.eventually_nhds] with y hc hi hr he
    exact cd_of_root hc hi hr.continuousAt
      (he.mono fun _ a => a.trans he.self_of_nhds.symm)
  · filter_upwards [hc.eventually_apply_eq_iff_implicitFunction hz hi'] with w hw he
    exact (hw.mp he).symm

omit [NormedSpace ℝ Z] in
private theorem newton_dist
    {f : Z → Z} {z : Z} {r : ℝ} (hz : ‖z‖ < r/2)
    (hf : ∀ w, ‖w‖ < r → dist (w - f w) z ≤ (1/2) * dist w z) :
    newton f = z := by
  apply newton_eq
  have h (n : ℕ) : dist (run f n) z ≤ (1/2)^n * ‖z‖ := by
    induction n with
    | zero =>
      change dist 0 z ≤ _
      simp
    | succ n ih =>
      have hp : (1/2:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hw := ih.trans (mul_le_mul_of_nonneg_right hp (norm_nonneg z))
      have hw' : ‖run f n‖ < r := by
        linarith [norm_le_norm_add_norm_sub' (run f n) z, dist_eq_norm (run f n) z]
      rw [run_succ, pow_succ', mul_assoc]
      exact (hf _ hw').trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero (fun _ => dist_nonneg) h
  have : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using this.mul_const ‖z‖

theorem newton_local [CompleteSpace X] [CompleteSpace Z]
    {f : X → Z → Z} {x : X}
    (hF : ∀ᶠ v in 𝓝 (x,0), ContDiffAt ℝ ∞ (uncurry f) v)
    (h0 : f x 0 = 0)
    (hd : HasFDerivAt (f x) (.id ℝ Z) 0) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (fun y => newton (f y)) y ∧ f y (newton (f y)) = 0 := by
  have hi : Bijective (fderiv ℝ (f x) 0) := by rw [hd.fderiv]; exact bijective_id
  obtain ⟨r, hr0, hr, he, _⟩ := implicit hF hi
  have he : ∀ᶠ y in 𝓝 x, f y (r y) = 0 := he.mono fun _ h => h.trans h0
  have hrT : Tendsto r (𝓝 x) (𝓝 0) :=
    hr0 ▸ hr.self_of_nhds.continuousAt.tendsto
  let D := fderiv ℝ (uncurry f) (x,0)
  have hs : HasStrictFDerivAt (uncurry f) D (x,0) :=
    hF.self_of_nhds.hasStrictFDerivAt (by decide)
  have hiD : D ∘L .inr ℝ X Z = .id ℝ Z := by
    have hw : HasFDerivAt (fun z => (x,z)) (.inr ℝ X Z) 0 :=
      (hasFDerivAt_const x 0).prodMk (hasFDerivAt_id 0)
    exact (hs.hasFDerivAt.comp 0 hw).unique hd
  have hk : ∀ᶠ p in 𝓝 (x,0), dist (p.2 - f p.1 p.2) (r p.1) ≤ (1/2) * dist p.2 (r p.1) := by
    have hT : Tendsto (fun p : X × Z => (p,(p.1,r p.1))) (𝓝 (x,0)) (𝓝 ((x,0),(x,0))) :=
      tendsto_id.prodMk_nhds (continuousAt_fst.tendsto.prodMk_nhds
        (hrT.comp continuousAt_fst.tendsto))
    filter_upwards [hT.eventually (hs.isLittleO.bound (by norm_num : (0:ℝ) < 1/2)),
      continuousAt_fst.tendsto.eventually he] with p hp hep
    rcases p with ⟨y,w⟩
    have hD : D (0,w-r y) = w-r y :=
      DFunLike.congr_fun hiD (w-r y)
    change ‖f y w - f y (r y) - D (y-y,w-r y)‖ ≤ (1/2) * ‖(y-y,w-r y)‖ at hp
    change f y (r y) = 0 at hep
    rw [hep, sub_zero, sub_self, hD, norm_sub_rev, sub_right_comm] at hp
    simpa [dist_eq_norm, Prod.norm_def] using hp
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.mp hk
  have heq : (fun y => newton (f y)) =ᶠ[𝓝 x] r := by
    filter_upwards [hrT.norm.eventually (gt_mem_nhds (show ‖(0:Z)‖ < ε/2 by simpa using half_pos hε)),
      Metric.eventually_nhds_iff.mpr
        (show ∃ s > 0, ∀ ⦃y⦄, dist y x < s → dist y x < ε from ⟨ε, hε, fun _ => id⟩)]
      with y hy hy'
    exact newton_dist hy fun w hw => h (y := (y,w)) (by simpa [Prod.dist_eq] using And.intro hy' hw)
  filter_upwards [heq.eventuallyEq_nhds, hr, he] with y hy hry hey
  exact ⟨hry.congr_of_eventuallyEq hy, hy.eq_of_nhds.symm ▸ hey⟩

end Yamabe.Degree.Naturality.PerturbationLift

end

/-!
## Equivariant smooth right inverse on an isolated solution set

A patching argument. Gluing is by multiplication of residual errors:
we can combine any two candidates so as to succeed wherever either did.
-/

@[expose] public noncomputable section
namespace Yamabe.Degree.Naturality

open Yamabe.Gauge Yamabe.Manifolds Yamabe.Fredholm
open Set Function Filter
open scoped Topology ContDiff

variable {G X E Z : Type}
    [Group G] [TopologicalSpace G] [Space G]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

variable (a : AffineAction G X) (b : G → E ≃L[ℝ] E) (c : G → Z ≃L[ℝ] Z)
  (K : Set X) (J : X → E →L[ℝ] Z)

private def Candidate (r : X → Z →L[ℝ] E) : Prop :=
  (∀ g x z, r (a.act g x) (c g z) = b g (r x z)) ∧
  ∀ x ∈ K, ∀ᶠ w in 𝓝 x, ContDiffAt ℝ ∞ r w

private def success (r : X → Z →L[ℝ] E) : Set X :=
  {w | RightInverse (r w) (J w)}

variable {a b c K J}
  (he : ∀ g x v, J (a.act g x) (b g v) = c g (J x v))
  (hs : ∀ x ∈ K, ∀ᶠ w in 𝓝 x, ContDiffAt ℝ ∞ J w)
include he hs

omit [CompleteSpace Z] in
private theorem glue {r s : X → Z →L[ℝ] E}
    (hr : Candidate a b c K r) (ht : Candidate a b c K s) :
    ∃ t, Candidate a b c K t ∧ success J r ⊆ success J t ∧ success J s ⊆ success J t := by
  let t w := r w + s w - (r w).comp ((J w).comp (s w))
  have eq (w z) : t w z = r w z + s w z - r w (J w (s w z)) := rfl
  refine ⟨t, ⟨?_,?_⟩, ?_, ?_⟩
  · intro g x z
    rw [eq, eq, hr.1, ht.1, he, hr.1, map_sub, map_add]
  · intro x hx
    filter_upwards [hr.2 x hx,ht.2 x hx,hs x hx] with w ur us uj
    exact (ur.add us).sub (ur.clm_comp (uj.clm_comp us))
  · intro w h z
    change RightInverse (r w) (J w) at h
    rw [eq,map_sub,map_add,h,h,add_sub_cancel_right]
  · intro w h z
    change RightInverse (s w) (J w) at h
    rw [eq,h,add_sub_cancel_left,h]

private theorem through {x : X} (hx : x ∈ K)
    {r : X → Z →L[ℝ] E} (hr : Candidate a b c K r) (hi : RightInverse (r x) (J x))
    (hb : ∀ U ∈ 𝓝 x, a.Stable U → ∃ φ : X → ℝ, ContDiff ℝ ∞ φ ∧
      (∀ g w, φ (a.act g w) = φ w) ∧ φ =ᶠ[𝓝 x] 1 ∧ tsupport φ ⊆ U) :
    ∃ t, Candidate a b c K t ∧ x ∈ interior (success J t) := by
  let d w := (J w).comp (r w)
  have de (g w z) : d (a.act g w) (c g z) = c g (d w z) := by
    change J _ (r _ _) = c g (J w (r w z)); rw [hr.1, he]
  let U := {w | (d w).IsInvertible}
  have stable : a.Stable U := by
    intro g w hw
    obtain ⟨e,he'⟩ := hw
    refine ⟨((c g).symm.trans e).trans (c g), ?_⟩
    apply ContinuousLinearMap.ext
    intro z
    obtain ⟨y,rfl⟩ := (c g).surjective z
    change c g (e.toContinuousLinearMap ((c g).symm (c g y))) = _
    rw [(c g).symm_apply_apply, de, he']
  have mem : U ∈ 𝓝 x := by
    have dc : ContinuousAt d x :=
      ((hs x hx).self_of_nhds.clm_comp (hr.2 x hx).self_of_nhds).continuousAt
    exact dc (ContinuousLinearEquiv.isOpen.mem_nhds
      ⟨.refl .., .symm (ContinuousLinearMap.ext hi)⟩)
  obtain ⟨φ,hφ,eqφ,nφ,ts⟩ := hb _ mem stable
  let t w := φ w • (r w).comp (d w).inverse
  refine ⟨t, ⟨?_,?_⟩, ?_⟩
  · intro g w z
    change φ _ • r _ ((d _).inverse _) = b g (φ w • r w ((d w).inverse z))
    rw [eqφ, map_smul]
    by_cases hw : φ w = 0
    · simp [hw]
    have i : (d w).IsInvertible := ts (subset_tsupport φ hw)
    have i' : (d (a.act g w)).IsInvertible := stable _ i
    have : (d (a.act g w)).inverse (c g z) = c g ((d w).inverse z) :=
      i'.injective (by rw [i'.self_apply_inverse,de,i.self_apply_inverse])
    rw [this, hr.1]
  · intro y hy
    filter_upwards [hr.2 y hy, hs y hy] with w ur uj
    by_cases hw : w ∈ tsupport φ
    · have i : (d w).IsInvertible := ts hw
      exact hφ.contDiffAt.smul
        (ur.clm_comp (i.contDiffAt_map_inverse.comp w (uj.clm_comp ur)))
    apply (contDiffAt_const (c := (0 : Z →L[ℝ] E))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hw] with v hv
    simp [t, hv]
  · apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [mem,nφ] with w hw h
    change (d w).IsInvertible at hw
    intro z
    change J w (φ w • r w ((d w).inverse z)) = z
    change φ w = 1 at h
    rw [h, one_smul]
    exact hw.self_apply_inverse z

theorem smooth_inverse
    (hc : IsCompact (a.orbitProjection '' K))
    (hr : ∀ x ∈ K, ∃ r : X → Z →L[ℝ] E, ContDiff ℝ ∞ r ∧
      (∀ g w z, r (a.act g w) (c g z) = b g (r w z)) ∧ RightInverse (r x) (J x))
    (hb : ∀ x ∈ K, ∀ U ∈ 𝓝 x, a.Stable U → ∃ φ : X → ℝ, ContDiff ℝ ∞ φ ∧
      (∀ g w, φ (a.act g w) = φ w) ∧ φ =ᶠ[𝓝 x] 1 ∧ tsupport φ ⊆ U) :
    ∃ r : X → Z →L[ℝ] E,
      (∀ g x z, r (a.act g x) (c g z) = b g (r x z)) ∧
      (∀ x ∈ K, ∀ᶠ w in 𝓝 x, ContDiffAt ℝ ∞ r w) ∧
      ∀ x ∈ K, RightInverse (r x) (J x) := by
  let I := {r // Candidate a b c K r}
  have : Nonempty I :=
    ⟨⟨fun _ => 0, fun _ _ _ => (map_zero _).symm,
      fun _ _ => Eventually.of_forall fun _ => contDiffAt_const⟩⟩
  let U (i : I) := a.orbitProjection '' interior (success J i.val)
  have covers : a.orbitProjection '' K ⊆ ⋃ i, U i := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨r,sm,eq,ri⟩ := hr x hx
    have cand : Candidate a b c K r :=
      ⟨eq, fun _ _ => Eventually.of_forall fun _ => sm.contDiffAt⟩
    obtain ⟨t,ht,mem⟩ := through he hs hx cand ri (hb x hx)
    exact mem_iUnion.mpr ⟨⟨t,ht⟩, x, mem,rfl⟩
  have dir : Directed (· ⊆ ·) U := by
    intro i j
    obtain ⟨t,ht,p,q⟩ := glue he hs i.property j.property
    exact ⟨⟨t,ht⟩, image_mono (interior_mono p), image_mono (interior_mono q)⟩
  obtain ⟨⟨r,h⟩,success⟩ := hc.elim_directed_cover U
    (fun _ => a.isOpenMap_q _ isOpen_interior) covers dir
  refine ⟨r,h.1,h.2,?_⟩
  intro x hx z
  obtain ⟨w,hw,eq⟩ := success ⟨x,hx,rfl⟩
  have ok : RightInverse (r w) (J w) := interior_subset hw
  obtain ⟨g,rfl⟩ := a.q_eq_q.mp eq
  obtain ⟨y,rfl⟩ := (c g).surjective z
  rw [h.1,he,ok]

end Yamabe.Degree.Naturality

end

/-!
## Lift a perturbation by equivariant correction
-/

@[expose] public noncomputable section
namespace Yamabe.Degree.Naturality

open Yamabe.Gauge Yamabe.Manifolds Yamabe.Fredholm
open Set Function Filter
open scoped Topology ContDiff

variable {G H X Y X' Y' : Type}
    [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
    [Group H] [TopologicalSpace H] [Space H] [LieGroup H]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X']
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [CompleteSpace Y']

variable {a : AffineAction G X} {b : SmoothRepresentation G Y} {a' : AffineAction H X'} {b' : SmoothRepresentation H Y'}
  {ρ : G →G H} {F : X → X'} {A : X → Y →L[ℝ] Y'} {d : ℕ}
  {f : X → Y} {f' : X' → Y'} {K : Set X} {K' : Set X'}
  {o : OrientationField a f} {o' : OrientationField a' f'}
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]

/-- Preconditions on an auxiliary operator `r` solving the linearized correction. -/
structure Solver (a : AffineAction G X) (b : SmoothRepresentation G Y) (K : Set X)
    (a' : AffineAction H X') (b' : SmoothRepresentation H Y') (f' : X' → Y') (ρ : G →G H)
    (F : X → X') (A : X → Y →L[ℝ] Y')
    (r : X → Y' →L[ℝ] Y × X') : Prop where
  equiv : ∀ g x z, r (a.act g x) (b'.lin (ρ g) z) =
    (b.lin g (r x z).1, a'.lin (ρ g) (r x z).2)
  sm : ∀ x ∈ K, ∀ᶠ w in 𝓝 x, ContDiffAt ℝ ∞ r w
  right : ∀ x ∈ K, RightInverse (r x) ((linearization a' f' (F x)).cokernelCone (A x))

variable {r : X → Y' →L[ℝ] Y × X'} {g : P → X' → Y'}

/-- Error in commutation under a trial correction. Formulated to
vanish at zero whenever the parameter is zero (so the chosen
perturbation through the source datum will really hit it exactly,
not just germwise). -/
private def error (F : X → X') (A : X → Y →L[ℝ] Y')
    (r : X → Y' →L[ℝ] Y × X') (g : P → X' → Y') (w : P × X) (z : Y') : Y' :=
  g 0 (F w.2) + A w.2 (r w.2 z).1 - g w.1 (F w.2 + (r w.2 z).2)

omit [CompleteSpace Y] [CompleteSpace X'] in
private theorem correction_local
    (h : Transfer a b f K a' b' (g 0) K' ρ F A d)
    (hr : Solver a b K a' b' (g 0) ρ F A r)
    (sg : ∀ x' ∈ K', ∀ᶠ w in 𝓝 (0,x'), ContDiffAt ℝ ∞ (uncurry g) w)
    {x : X} (hx : x ∈ K) :
    ∀ᶠ w in 𝓝 (0,x),
      ContDiffAt ℝ ∞ (fun w => PerturbationLift.newton (error F A r g w)) w ∧
      error F A r g w (PerturbationLift.newton (error F A r g w)) = 0 := by
  have sF := h.smooth x hx
  have sr := hr.sm x hx
  have s := sg _ (h.maps hx)
  apply PerturbationLift.newton_local
  · let p : (P × X) × Y' := ((0,x),0)
    let u (v : (P × X) × Y') := ((0:P), F v.1.2)
    let m (v : (P × X) × Y') := (v.1.1, F v.1.2 + (r v.1.2 v.2).2)
    have su (v : (P × X) × Y') (hf : ContDiffAt ℝ ∞ F v.1.2) : ContDiffAt ℝ ∞ u v :=
      contDiffAt_const.prodMk (hf.comp v contDiffAt_fst.snd)
    have sm (v : (P × X) × Y') (hf : ContDiffAt ℝ ∞ F v.1.2) (hr : ContDiffAt ℝ ∞ r v.1.2) :
        ContDiffAt ℝ ∞ m v :=
      contDiffAt_fst.fst.prodMk ((hf.comp v contDiffAt_fst.snd).add
        ((hr.comp v contDiffAt_fst.snd).clm_apply contDiffAt_snd).snd)
    have tu := (su p sF.self_of_nhds).continuousAt
    have tm : Tendsto m (𝓝 p) (𝓝 (0,F x)) := by
      rw [show (0,F x) = m p by simp [m,p]]
      exact (sm p sF.self_of_nhds sr.self_of_nhds).continuousAt
    have tx : Tendsto (fun v => v.1.2) (𝓝 p) (𝓝 x) := continuousAt_fst.snd
    filter_upwards [tu.eventually s, tm.eventually s, tx.eventually sF,
      tx.eventually sr, tx.eventually (h.smooth_op x hx)] with v hu hm hf hr ha
    exact ((hu.comp v (su v hf)).add ((ha.comp v contDiffAt_fst.snd).clm_apply
      ((hr.comp v contDiffAt_fst.snd).clm_apply contDiffAt_snd).fst)).sub
      (hm.comp v (sm v hf hr))
  · simp [error]
  · have dg : DifferentiableAt ℝ (g 0) (F x) :=
      (s.self_of_nhds.comp (F x) (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
        (by decide)
    have dg' : HasFDerivAt (g 0) (fderiv ℝ (g 0) (F x)) (F x + (r x 0).2) := by
      simpa using dg.hasFDerivAt
    have dr := (r x).hasFDerivAt (x := 0)
    refine ((((A x).hasFDerivAt.comp 0 dr.fst).const_add (g 0 (F x))).sub
      (dg'.comp 0 (dr.snd.const_add (F x)))).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun z => ?_
    have e := hr.right x hx z
    rw [OperatorPair.cokernelCone_apply] at e
    exact e

omit [CompleteSpace Y] [CompleteSpace X'] in
theorem lift_correction
    (h : Transfer a b f K a' b' (g 0) K' ρ F A d)
    (hv : OrientedEquation a b f K o)
    (hr : Solver a b K a' b' (g 0) ρ F A r)
    (eg : ∀ p, Equivariant a' b' (g p))
    (sg : ∀ x' ∈ K', ∀ᶠ w in 𝓝 (0,x'), ContDiffAt ℝ ∞ (uncurry g) w) :
    ∃ (l : P → X → Y) (m : P → X → X'),
      l 0 = f ∧ m 0 = F ∧
      (∀ p, Equivariant a b (l p)) ∧
      (∀ p u x, m p (a.act u x) = a'.act (ρ u) (m p x)) ∧
      (∀ x ∈ K, ∀ᶠ w in 𝓝 (0,x), ContDiffAt ℝ ∞ (uncurry l) w) ∧
      (∀ x ∈ K, ∀ᶠ w in 𝓝 (0,x), ContDiffAt ℝ ∞ (uncurry m) w) ∧
      (∀ x ∈ K, ∀ᶠ w in 𝓝 (0,x), g w.1 (m w.1 w.2) = A w.2 (l w.1 w.2)) := by
  let z w := PerturbationLift.newton (error F A r g w)
  let R (w : P × X) := r w.2 (z w)
  have zero x : R (0,x) = 0 := by
    have : z (0,x) = 0 := PerturbationLift.newton_zero (by simp [error])
    simp [R,this]
  have affine u x y : a'.act u x + a'.lin u y = a'.act u (x+y) := by
    rw [AffineAction.act,AffineAction.act,map_add]; abel
  have equiv p u x : R (p,a.act u x) =
      (b.lin u (R (p,x)).1, a'.lin (ρ u) (R (p,x)).2) := by
    have ze : z (p,a.act u x) = b'.lin (ρ u) (z (p,x)) := by
      apply PerturbationLift.newton_naturality
      intro v
      simp only [error,h.equiv,hr.equiv,h.equiv_op,affine,
        eg _ _ _,map_sub,map_add]
    unfold R
    rw [ze]
    exact hr.equiv _ _ _
  have smooth x (hx : x ∈ K) :
      ∀ᶠ w in 𝓝 (0,x), ContDiffAt ℝ ∞ R w := by
    filter_upwards [correction_local h hr sg hx,
      continuousAt_snd.eventually (hr.sm x hx)] with w hw hs
    exact (hs.comp w contDiffAt_snd).clm_apply hw.1
  refine ⟨fun p x => f x + (R (p,x)).1, fun p x => F x + (R (p,x)).2,
    by simp [zero], by simp [zero], ?_, ?_, ?_, ?_, ?_⟩
  · intro p u x
    dsimp only
    rw [hv.equiv,equiv,map_add]
  · intro p u x
    dsimp only
    rw [h.equiv,equiv]
    exact affine _ _ _
  · intro x hx
    filter_upwards [smooth x hx,continuousAt_snd.eventually (hv.sound x hx)] with w hr hf
    exact (hf.sm.comp w contDiffAt_snd).add hr.fst
  · intro x hx
    filter_upwards [smooth x hx,continuousAt_snd.eventually (h.smooth x hx)] with w hr hf
    exact (hf.comp w contDiffAt_snd).add hr.snd
  · intro x hx
    filter_upwards [correction_local h hr sg hx,
      continuousAt_snd.eventually (h.comm x hx)] with w hw eq
    rw [map_add, ←eq]
    exact (sub_eq_zero.mp hw.2).symm

end Yamabe.Degree.Naturality

end

end OAI
