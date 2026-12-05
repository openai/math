module

public import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Analysis.Convex.PartitionOfUnity
public import Mathlib.Analysis.Normed.Module.Convex

namespace OAI

/-!
# Stable lifting

The aim is to lift a compact parameter family in the space of configurations to
regular perturbed solutions of the equation, after some finite stabilization,
agreeing on the subset where the family was already a solution. Here we set up
an abstract analytic `LiftProblem` and prove `LiftProblem.lift` to that effect.

Strategies:

* First lift to solutions of an infinite stabilization, using rough scalar
  coefficients, the spanning hypothesis and partition of unity.
* Along that lift add finitely many extra stabilizers giving surjective linearization
  in config + extra params.
* Near the family, retract to solutions without altering rough params, via
  implicit functions then cut-and-paste of the deformation retractions.
* Approximate the rough params by finitely many stabilizers and apply retraction.

-/

public section
noncomputable section

namespace Yamabe.Continuation.StratumInduction.Lifting

open Set Filter Topology

section

/-!
## Split surjectivity and local corrections
-/

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]

@[expose]
def SplitSurjective (f : X →L[ℝ] Y) : Prop :=
  ∃ R : Y →L[ℝ] X, ∀ y, f (R y) = y

namespace SplitSurjective

theorem larger {f : X →L[ℝ] Y} {g : Z →L[ℝ] Y} (hf : SplitSurjective f)
    (A : X →L[ℝ] Z) (h : ∀ x, g (A x) = f x) : SplitSurjective g := by
  obtain ⟨R, hR⟩ := hf
  exact ⟨A ∘L R, fun y => (h (R y)).trans (hR y)⟩

theorem eventually [CompleteSpace Y] {f : X →L[ℝ] Y} (hf : SplitSurjective f) :
    ∀ᶠ g in 𝓝 f, SplitSurjective g := by
  obtain ⟨R, hR⟩ := hf
  have hinv : IsOpen {z : Y →L[ℝ] Y | z.IsInvertible} := ContinuousLinearEquiv.isOpen
  have hf : (f ∘L R).IsInvertible :=
    ⟨ContinuousLinearEquiv.refl .., ContinuousLinearMap.ext fun y => (hR y).symm⟩
  have hc : Continuous fun g : X →L[ℝ] Y => g ∘L R := by fun_prop
  filter_upwards [(hinv.preimage hc).mem_nhds hf] with g hg
  change (g ∘L R).IsInvertible at hg
  exact ⟨R ∘L (g ∘L R).inverse, fun y =>
    DFunLike.congr_fun hg.self_comp_inverse y⟩

end SplitSurjective

/-- Local continuous correction along prescribed directions. -/
theorem local_correct [CompleteSpace X] [CompleteSpace Y]
    {f : X → Y} {x : X} (hf : ContDiffAt ℝ 1 f x) (h0 : f x = 0)
    (A : Z →L[ℝ] X) (hs : SplitSurjective (fderiv ℝ f x ∘L A)) :
    ∃ c : X → Z, ∀ᶠ x' in 𝓝 x, ContinuousAt c x' ∧
      f (x' + A (c x')) = 0 ∧ (f x' = 0 → c x' = 0) := by
  obtain ⟨R, hR⟩ := hs
  let z : X × Y := (x, 0)
  let b : X × Y →L[ℝ] X := .fst .. + (A ∘L R ∘L .snd ..)
  have hz : b z = x := by simp [b, z]
  have d : HasStrictFDerivAt f (fderiv ℝ f x) (b z) :=
    by rw [hz]; exact hf.hasStrictFDerivAt one_ne_zero
  have df := d.comp z b.hasStrictFDerivAt
  have hi : ((fderiv ℝ f x ∘L b) ∘L ContinuousLinearMap.inr ℝ X Y).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.refl .., ContinuousLinearMap.ext fun y => ?_⟩
    simpa [b] using (hR y).symm
  let φ := df.implicitFunctionOfProdDomain hi
  refine ⟨R ∘ φ, ?_⟩
  obtain ⟨K, s, hxs, hlip⟩ :=
    (df.hasStrictFDerivAt_implicitFunctionOfProdDomain hi).exists_lipschitzOnWith
  have ht : Tendsto (fun a => (a, 0)) (𝓝 x) (𝓝 z) :=
    continuousAt_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [eventually_mem_nhds_iff.mpr hxs,
    df.eventually_apply_implicitFunctionOfProdDomain hi,
    ht.eventually (df.eventually_apply_eq_iff_implicitFunctionOfProdDomain hi)]
    with a ha hφ hiff
  refine ⟨R.continuous.continuousAt.comp (hlip.continuousOn.continuousAt ha),
    hφ.trans (by simp [hz, h0]), fun h0' => ?_⟩
  have e : φ a = 0 := hiff.mp (by
    change f (a + A (R 0)) = f (b z)
    simp [hz, h0, h0'])
  simp [e]

end

section

/-!
## A Banach equation with scalar-spanning stabilizers

Fix the following notation:

* `f : X → Y` the equation, interested in its zeros. In the intended use `X`
  already includes finite parameters from a path/stabilization.
* `Q` the configuration space modulo gauge. We need almost none of the usual
  assumptions (properness, freeness, smooth quotient etc.). We use that
  `proj : X → Q` has continuous local sections at the points of interest,
  and that the equation and perturbations transform linearly on each fiber.
* `U ⊆ X` the open locus we're working on, where we have the scalar span condition.
* `p i : X → Y` the allowable perturbations ("probes"). One can introduce
  finitely many at will, each with a new real parameter.
* `R` the rough scalar space, a Banach space with a bounded bilinear action `a` on
  `Y`. Probe stabilization by `R` coefficients is only used as an intermediate
  step; the final stabilization must only involve real parameters. To get back
  to the finite case we assume that probes are closed, as functions on `U`, under
  multiplying by scalars from a dense subset `D` of `R`.
-/

variable {I X Y R Q : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup R] [NormedSpace ℝ R] [TopologicalSpace Q]

structure LiftProblem (I X Y R Q : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup R] [NormedSpace ℝ R] [TopologicalSpace Q] where
  U : Set X
  proj : X → Q
  f : X → Y
  p : I → X → Y
  a : R →L[ℝ] Y →L[ℝ] Y
  D : Set R
  open_domain : IsOpen U
  continuous_projection : Continuous proj
  lifts (x : X) (hx : x ∈ U) : ∃ l : Q → X, l (proj x) = x ∧
    ∀ᶠ z in 𝓝 (proj x), ContinuousAt l z ∧ proj (l z) = z
  regular : ContDiff ℝ 1 f
  regP (i : I) : ContDiff ℝ 1 (p i)
  compactP (i : I) (x : X) : IsCompactOperator (fderiv ℝ (p i) x)
  moves (x y : X) (h : proj x = proj y) :
    ∃ L : Y →L[ℝ] Y, L (f x) = f y ∧ ∀ i, L (p i x) = p i y
  dense : Dense D
  times (i : I) (r : R) (hr : r ∈ D) : ∃ j, ∀ x ∈ U, p j x = a r (p i x)
  span (x : X) (hx : x ∈ U) :
    ∃ (n : ℕ) (is : Fin n → I) (b : Fin n → (Y →L[ℝ] R)),
      ∀ y, (∑ j, a (b j y) (p (is j) x)) = y
  /-- Surjective finite completion, supplied by Fredholm theory.
  (The locally available probes automatically satisfy the density clause.) -/
  stabilize (x : X) (hx : x ∈ U)
      (h : Dense (Submodule.span ℝ (range fun i => p i x) : Set Y))
      (K : X →L[ℝ] Y) (hK : IsCompactOperator K) :
    ∃ (J : Type) (_ : Fintype J) (is : J → I)
      (R : Y →L[ℝ] X) (b : J → Y →L[ℝ] ℝ),
      ∀ y, fderiv ℝ f x (R y) + K (R y) + ∑ j, b j y • p (is j) x = y

namespace LiftProblem
variable (P : LiftProblem I X Y R Q)

@[expose]
def rough {J : Type} [Fintype J] (l : J → I) (x : X) (v : J → R) : Y :=
  P.f x + ∑ j, P.a (v j) (P.p (l j) x)

@[expose]
def fin {J : Type} [Fintype J] (l : J → I) (x : X) (v : J → ℝ) : Y :=
  P.f x + ∑ j, v j • P.p (l j) x

variable {J : Type} [Fintype J]

theorem smooth_fin (l : J → I) : ContDiff ℝ 1 (Function.uncurry (P.fin l)) := by
  have hr := P.regular
  have hp := P.regP
  unfold fin Function.uncurry
  fun_prop

theorem travels (l : J → I) (x y : X) (hx : x ∈ P.U) (hy : y ∈ P.U)
    (h : P.proj x = P.proj y) :
    ∃ L : Y →L[ℝ] Y, (∀ v, L (P.rough l x v) = P.rough l y v) ∧
      ∀ i, L (P.p i x) = P.p i y := by
  obtain ⟨L, hf, hp⟩ := P.moves x y h
  refine ⟨L, fun v => ?_, hp⟩
  unfold rough
  rw [map_add, map_sum, hf]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  refine closure_minimal (s := P.D)
      (t := {r | L (P.a r (P.p (l j) x)) = P.a r (P.p (l j) y)})
      ?_ (isClosed_eq (by fun_prop) (by fun_prop)) (P.dense (v j))
  · intro r hr
    simp only [mem_ofPred_eq]
    obtain ⟨i, hi⟩ := P.times (l j) r hr
    rw [← hi _ hx, ← hi _ hy, hp]

theorem probe_dense (x : X) (hx : x ∈ P.U) :
    Dense (Submodule.span ℝ (range fun i => P.p i x) : Set Y) := by
  let M := (Submodule.span ℝ (range fun i => P.p i x)).topologicalClosure
  intro y
  change y ∈ M
  obtain ⟨n, is, b, hb⟩ := P.span x hx
  rw [← hb y]
  refine M.sum_mem ?_
  intro j _
  let g r := P.a r (P.p (is j) x)
  refine closure_minimal (t := g ⁻¹' M) ?_
    ((Submodule.isClosed_topologicalClosure _).preimage (by unfold g; fun_prop)) (P.dense (b j y))
  intro r hr
  obtain ⟨i, hi⟩ := P.times (is j) r hr
  exact subset_closure (Submodule.subset_span ⟨i, hi x hx⟩)

theorem rough_deriv (l : J → I) (x : X) (v : J → R) :
    ∃ K : X →L[ℝ] Y, IsCompactOperator K ∧
      HasFDerivAt (fun x' => P.rough l x' v) (fderiv ℝ P.f x + K) x := by
  let T j := P.a (v j) ∘L fderiv ℝ (P.p (l j)) x
  have hT (j : J) : IsCompactOperator (T j) :=
    (P.compactP _ _).clm_comp (P.a (v j))
  refine ⟨∑ j, T j, ?_, ?_⟩
  · classical
    induction (Finset.univ : Finset J) using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact isCompactOperator_zero
    | insert j s hj ih =>
      rw [Finset.sum_insert hj]
      exact (hT j).add ih
  · unfold rough
    exact ((P.regular.differentiable one_ne_zero x).hasFDerivAt).add
      (HasFDerivAt.fun_sum fun j _ =>
        ((P.a (v j)).hasFDerivAt.comp x
          ((P.regP (l j)).differentiable one_ne_zero x).hasFDerivAt))

end LiftProblem

end

section

/-!
## The intermediate infinite scalar stabilization

Here and below, finite lists such as `l` are modeled as functions on finite types,
and we can adjoin more entries (even duplicates). We now show, given any compact
Hausdorff family `K` in the quotient configuration space `Q` (within `proj '' U`),
how to find a finite list `l` of probes so the family lifts to solutions stabilized
with that list and rough scalar parameters (`lift_rough`).

* At each point, stabilization is an *affine* equation in the new parameters;
  `send` is the linear part. From the `span` assumption we can make this split onto by
  using enough probes. Split surjectivity persists at nearby points and for bigger
  lists. Hence, by compactness, we can arrange split surjectivity along the family.
* Now we can always solve for the stabilizing parameters. And we can solve locally
  continuously since a bounded right inverse of a fixed bounded linear map extends
  continuously to nearby maps by Neumann series. Thus we can also ensure the parameters
  vanish wherever the unstabilized equation was already satisfied.
* To be precise about these arguments: we use local sections to move between X and Q,
  and don't mind checking split surjectivity at some point in a fiber instead of all.
  If parameters work at one representative, they work for all by equivariance.
* Patch local lifts by partition of unity on K: at each point the working parameters
  form a convex set.
-/

namespace LiftProblem

variable {I X Y R Q : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup R] [NormedSpace ℝ R] [TopologicalSpace Q]
variable (P : LiftProblem I X Y R Q)

variable {J : Type} [Fintype J]

@[expose]
def allowed (l : J → I) (q : Q) : Set (J → R) :=
  {v | ∀ x ∈ P.U, P.proj x = q → P.rough l x v = 0 ∧ (P.f x = 0 → v = 0)}

@[expose]
def send (l : J → I) (x : X) : (J → R) →L[ℝ] Y :=
  ∑ j : J, P.a.flip (P.p (l j) x) ∘L ContinuousLinearMap.proj j

theorem rough_eq (l : J → I) (x : X) (v) :
    P.rough l x v = P.f x + P.send l x v := by
  simp [rough, send]

theorem convex_allowed (l : J → I) (q : Q) : Convex ℝ (P.allowed l q) := by
  intro u hu v hv a b _ _ hab x hx hq
  obtain ⟨eu, zu⟩ := hu x hx hq
  obtain ⟨ev, zv⟩ := hv x hx hq
  refine ⟨?_, fun hz => by rw [zu hz, zv hz]; simp⟩
  rw [rough_eq] at eu ev ⊢
  replace eu := eq_neg_of_add_eq_zero_right eu
  replace ev := eq_neg_of_add_eq_zero_right ev
  rw [map_add, map_smul, map_smul, eu, ev, ← add_smul, hab, one_smul,
    add_neg_cancel]

theorem split_here (x : X) (hx : x ∈ P.U) :
    ∃ (J : Type) (_ : Fintype J) (l : J → I), SplitSurjective (P.send l x) := by
  obtain ⟨n, l, b, hb⟩ := P.span x hx
  refine ⟨_, inferInstance, l, .pi b, fun y => ?_⟩
  simpa [send] using hb y

theorem locally_allowed [CompleteSpace Y]
    (x : X) (hx : x ∈ P.U) (l : J → I) (hs : SplitSurjective (P.send l x)) :
    ∃ u : Q → (J → R), ∀ᶠ q in 𝓝 (P.proj x),
      ContinuousAt u q ∧ u q ∈ P.allowed l q := by
  obtain ⟨g, hgx, hg⟩ := P.lifts x hx
  have ht : Tendsto g (𝓝 (P.proj x)) (𝓝 x) :=
    by simpa only [hgx] using hg.self_of_nhds.1.tendsto
  obtain ⟨S, hS⟩ := hs
  let A y := P.send l y ∘L S
  have cA : Continuous A := by
    have cp (i) := (P.regP i).continuous
    unfold A send
    fun_prop
  let u y := S ((Ring.inverse (A y)) (-P.f y))
  refine ⟨u ∘ g, ?_⟩
  have hA : A x = 1 := ContinuousLinearMap.ext hS
  have hy : ∀ᶠ y in 𝓝 x, y ∈ P.U ∧ IsUnit (A y) :=
    eventually_mem_set.mpr ((P.open_domain.inter (Units.isOpen.preimage cA)).mem_nhds
      ⟨hx, (by show IsUnit (A x); rw [hA]; exact isUnit_one)⟩)
  filter_upwards [hg, ht.eventually hy] with q hq hq'
  refine ⟨?_, fun z hz hqz => ?_⟩
  · have ci : ContinuousAt Ring.inverse (A (g q)) := by
      obtain ⟨r, hr⟩ := hq'.2
      exact hr ▸ NormedRing.inverse_continuousAt r
    have cu : ContinuousAt u (g q) :=
      S.continuous.continuousAt.comp
        ((ci.comp cA.continuousAt).clm_apply (P.regular.continuous.continuousAt.neg))
    exact cu.comp hq.1
  · have he : P.send l (g q) (u (g q)) = -P.f (g q) :=
      DFunLike.congr_fun (Ring.mul_inverse_cancel _ hq'.2) _
    have e := hq.2.trans hqz.symm
    constructor
    · obtain ⟨L, hL, -⟩ := P.travels l (g q) z hq'.1 hz e
      rw [← hL, rough_eq, Function.comp_apply, he, add_neg_cancel, map_zero]
    · intro hz
      obtain ⟨L, hL, -⟩ := P.moves z (g q) e.symm
      simp [u, ← hL, hz]

theorem split_globally [CompleteSpace Y]
    (C : Set Q) (hC : IsCompact C) (hU : C ⊆ P.proj '' P.U) :
    ∃ (J : Type) (_ : Fintype J) (l : J → I),
      ∀ q ∈ C, ∃ x ∈ P.U, P.proj x = q ∧ SplitSurjective (P.send l x) := by
  classical
  let ready (C : Set Q) := ∃ (J : Type) (_ : Fintype J) (l : J → I),
    ∀ q ∈ C, ∃ x ∈ P.U, P.proj x = q ∧ SplitSurjective (P.send l x)
  change ready C
  refine hC.induction_on ?_ ?_ ?_ ?_
  · exact ⟨Empty, inferInstance, Empty.elim, fun _ => False.elim⟩
  · rintro A B hAB ⟨J, hJ, l, h⟩
    exact ⟨J, hJ, l, fun q hq => h q (hAB hq)⟩
  · rintro A B ⟨Ja, ha, la, hA⟩ ⟨Jb, hb, lb, hB⟩
    refine ⟨_, inferInstance, Sum.elim la lb, ?_⟩
    rintro q (hq|hq)
    · obtain ⟨x, hx, hq, hs⟩ := hA q hq
      exact ⟨x, hx, hq, hs.larger
        (.pi (Sum.elim (fun j => .proj j) (fun _ => 0)))
        (by simp [send, Fintype.sum_sum_type])⟩
    · obtain ⟨x, hx, hq, hs⟩ := hB q hq
      exact ⟨x, hx, hq, hs.larger
        (.pi (Sum.elim (fun _ => 0) (fun j => .proj j)))
        (by simp [send, Fintype.sum_sum_type])⟩
  · intro q hq
    obtain ⟨x, hx, rfl⟩ := hU hq
    obtain ⟨J, F, l, hs⟩ := P.split_here x hx
    obtain ⟨g, hgx, hg⟩ := P.lifts x hx
    let V := {z | g z ∈ P.U ∧ P.proj (g z) = z ∧ SplitSurjective (P.send l (g z))}
    refine ⟨V, mem_nhdsWithin_of_mem_nhds ?_, J, F, l, fun z hz => ⟨g z, hz⟩⟩
    have ht : Tendsto g (𝓝 (P.proj x)) (𝓝 x) :=
      by simpa only [hgx] using hg.self_of_nhds.1.tendsto
    have cs : Continuous (P.send l) := by
      have cp (i) := (P.regP i).continuous
      unfold send
      fun_prop
    filter_upwards [hg, ht.eventually
      (eventually_mem_set.mpr (P.open_domain.mem_nhds hx)),
      ht.eventually ((cs.tendsto _).eventually hs.eventually)] with z hz hu hs'
    exact ⟨hu, hz.2, hs'⟩

theorem lift_rough [CompleteSpace Y] {K : Type} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] (e : C(K, Q)) (he : ∀ k, e k ∈ P.proj '' P.U) :
    ∃ (J : Type) (_ : Fintype J) (l : J → I) (v : C(K, J → R)),
      ∀ k, v k ∈ P.allowed l (e k) := by
  obtain ⟨J, F, l, h⟩ := P.split_globally _ (isCompact_range e.continuous)
    (range_subset_iff.mpr he)
  refine ⟨J, F, l, exists_continuous_forall_mem_convex_of_local
    (fun k => P.convex_allowed l (e k)) ?_⟩
  intro k
  obtain ⟨x, hx, hxk, hs⟩ := h (e k) (mem_range_self _)
  obtain ⟨u, hu⟩ := P.locally_allowed x hx l hs
  rw [hxk] at hu
  exact ⟨_, (e.continuous.tendsto k).eventually hu, u ∘ e,
    fun _ hz => (hz.1.comp e.continuous.continuousAt).continuousWithinAt,
    fun _ hz => hz.2⟩

end LiftProblem

end

section

/-!
## Regularizing near the intermediate lift

Next we add another list `m` of probes, this time with real coefficients, so as
to have *regular* solutions in the following sense. The derivative of the stabilized
equation should be split onto in the directions of X and new real params (ignoring the
rough params). At any one point such a list exists by the `stabilize` assumption,
since derivatives of the rough-stabilizing terms are compact in X directions.
Therefore, once again, by persistence of split surjectivity and compactness, we can
attain regularity all along the rough-lifted family (`regular_cover`).
-/

namespace LiftProblem

variable {I X Y R Q : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup R] [NormedSpace ℝ R] [TopologicalSpace Q]
variable (P : LiftProblem I X Y R Q)

variable {J S : Type} [Fintype J] [Fintype S]

@[expose]
def full (l : J → I) (m : S → I) (u : X × (J → R) × (S → ℝ)) : Y :=
  P.rough l u.1 u.2.1 + ∑ i, u.2.2 i • P.p (m i) u.1

theorem full_smooth (l : J → I) (m : S → I) : ContDiff ℝ 1 (P.full l m) := by
  have hf := P.regular
  have hp := P.regP
  unfold full rough
  fun_prop

@[expose]
def Along : (X × (S → ℝ)) →L[ℝ] X × (J → R) × (S → ℝ) :=
  .prod (.fst ..) (.prod 0 (.snd ..))

@[expose]
def Regular (l : J → I) (m : S → I) (u : X × (J → R) × (S → ℝ)) : Prop :=
  SplitSurjective (fderiv ℝ (P.full l m) u ∘L Along)

@[expose]
def row (x : X) (m : S → I) : (S → ℝ) →L[ℝ] Y :=
  ∑ i, (ContinuousLinearMap.proj i).smulRight (P.p (m i) x)

theorem full_zero_deriv (l : J → I) (m : S → I) (x : X) (v : J → R)
    (dx : X) (dw : S → ℝ) :
    fderiv ℝ (P.full l m) (x, v, 0) (Along (dx, dw)) =
      fderiv ℝ (fun y => P.rough l y v) x dx + ∑ i, dw i • P.p (m i) x := by
  let A : X →L[ℝ] X × (J → R) × (S → ℝ) := .inl ..
  let B : (S → ℝ) →L[ℝ] X × (J → R) × (S → ℝ) :=
    .prod 0 (.inr ..)
  have d := ((P.full_smooth l m).differentiable one_ne_zero (x, v, 0)).hasFDerivAt
  have da : HasFDerivAt (fun y => (y, v, (0:S → ℝ))) A x :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
  have db : HasFDerivAt (fun w => (x, v, w)) B 0 :=
    (hasFDerivAt_const _ _).prodMk ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))
  have hb : HasFDerivAt (fun w => P.full l m (x, v, w)) (P.row x m) 0 := by
    have e : (fun w => P.full l m (x, v, w)) = fun w => P.rough l x v + P.row x m w := by
      ext
      simp [row, full]
    rw [e]
    exact (P.row x m).hasFDerivAt.const_add (P.rough l x v)
  have ea : fderiv ℝ (fun y => P.rough l y v) x =
      fderiv ℝ (P.full l m) (x, v, 0) ∘L A := by
    simpa [Function.comp_def, full] using (d.comp x da).fderiv
  have eb : fderiv ℝ (P.full l m) (x, v, 0) ∘L B = P.row x m := by
    have dc := d.comp (f := fun w => (x, v, w)) 0 db
    exact dc.unique hb
  have e : Along (dx, dw) = A dx + B dw := by simp [Along, A, B]
  rw [e, map_add, ea]
  simpa [row] using DFunLike.congr_fun eb dw

theorem regular_here (l : J → I) (x : X) (hx : x ∈ P.U) (v : J → R) :
    ∃ (S : Type) (_ : Fintype S) (m : S → I), P.Regular l m (x, v, 0) := by
  obtain ⟨K, hK, hDK⟩ := P.rough_deriv l x v
  obtain ⟨S, F, m, A, b, h⟩ := P.stabilize x hx (P.probe_dense x hx) K hK
  refine ⟨S, F, m, A.prod (.pi b), fun y => ?_⟩
  rw [ContinuousLinearMap.comp_apply]
  rw [ContinuousLinearMap.prod_apply, P.full_zero_deriv, hDK.fderiv]
  exact h y

theorem regular_more (l : J → I) (x : X) (v : J → R) {S' : Type} [Fintype S']
    (m : S → I) (m' : S' → I) :
    P.Regular l m (x, v, 0) ∨ P.Regular l m' (x, v, 0) →
      P.Regular l (Sum.elim m m') (x, v, 0) := by
  rintro (h|h)
  · let f : (S → ℝ) →L[ℝ] (S ⊕ S' → ℝ) := .pi (Sum.elim
      (fun i => .proj i) (fun _ => 0))
    refine SplitSurjective.larger h (.prod (.fst ..) (f ∘L .snd ..)) ?_
    rintro ⟨dx, dw⟩
    simp [f, P.full_zero_deriv, Fintype.sum_sum_type]
  · let f : (S' → ℝ) →L[ℝ] (S ⊕ S' → ℝ) := .pi (Sum.elim
      (fun _ => 0) (fun i => .proj i))
    refine SplitSurjective.larger h (.prod (.fst ..) (f ∘L .snd ..)) ?_
    rintro ⟨dx, dw⟩
    simp [f, P.full_zero_deriv, Fintype.sum_sum_type]

theorem regular_near [CompleteSpace Y] {l : J → I} {m : S → I} {p}
    (hp : P.Regular l m p) : ∀ᶠ q in 𝓝 p, P.Regular l m q := by
  have h := (P.full_smooth l m).continuous_fderiv one_ne_zero
  have hc : Continuous fun q => fderiv ℝ (P.full l m) q ∘L Along := by fun_prop
  exact (hc.tendsto _).eventually hp.eventually

theorem regular_cover [CompleteSpace Y] (l : J → I) {C : Set (Q × (J → R))}
    (hC : IsCompact C) (hU : ∀ q ∈ C, q.1 ∈ P.proj '' P.U) :
    ∃ (S : Type) (_ : Fintype S) (m : S → I),
      ∀ q ∈ C, ∃ x ∈ P.U, P.proj x = q.1 ∧ P.Regular l m (x, q.2, 0) := by
  let ready (C : Set (Q × (J → R))) :=
    ∃ (S : Type) (_ : Fintype S) (m : S → I),
      ∀ q ∈ C, ∃ x ∈ P.U, P.proj x = q.1 ∧ P.Regular l m (x, q.2, 0)
  change ready C
  refine hC.induction_on ?_ ?_ ?_ ?_
  · exact ⟨Empty, inferInstance, Empty.elim, fun _ => False.elim⟩
  · rintro A B hAB ⟨S, F, m, h⟩
    exact ⟨S, F, m, fun q hq => h q (hAB hq)⟩
  · rintro A B ⟨S, F, m, h⟩ ⟨S', F', m', h'⟩
    refine ⟨_, inferInstance, Sum.elim m m', ?_⟩
    rintro q (hq|hq)
    · obtain ⟨x, hx, hxq, hr⟩ := h q hq
      exact ⟨x, hx, hxq, P.regular_more l _ _ _ _ (Or.inl hr)⟩
    · obtain ⟨x, hx, hxq, hr⟩ := h' q hq
      exact ⟨x, hx, hxq, P.regular_more l _ _ _ _ (Or.inr hr)⟩
  · rintro ⟨q, v⟩ hq
    obtain ⟨x, hx, hxq⟩ := hU _ hq
    change P.proj x = q at hxq
    subst q
    obtain ⟨S, F, m, hr⟩ := P.regular_here l x hx v
    obtain ⟨g, hgx, hg⟩ := P.lifts x hx
    refine ⟨{z | ∃ x ∈ P.U, P.proj x = z.1 ∧ P.Regular l m (x, z.2, 0)},
      mem_nhdsWithin_of_mem_nhds ?_, S, F, m, fun _ h => h⟩
    let ht := continuous_fst.tendsto (P.proj x, v)
    have hx' : Tendsto (fun z => g z.1) (𝓝 (P.proj x, v)) (𝓝 x) :=
      (show Tendsto g _ (𝓝 x) by simpa only [hgx] using
        hg.self_of_nhds.1.tendsto).comp ht
    have ht' : Tendsto (fun z => (g z.1, z.2, (0 : S → ℝ)))
        (𝓝 (P.proj x, v)) (𝓝 (x, v, 0)) :=
      hx'.prodMk_nhds
        ((continuous_snd.tendsto (P.proj x, v)).prodMk_nhds tendsto_const_nhds)
    filter_upwards [ht'.eventually (P.regular_near hr), ht.eventually hg,
      hx'.eventually (eventually_mem_set.mpr (P.open_domain.mem_nhds hx))]
      with z hz hg hu
    exact ⟨g z.1, hu, hg.2, hz⟩

end LiftProblem

end

section

/-!
## Patching local retractions near a compact family

Topological lemma: suppose we're given a family `s` of points in some space Z
and, locally in Z near each such point, we can deform a neighborhood into "good"
points (fixing good points, preserving some projection). We paste such deformation
retractions together to get a continuous retraction near the graph of the family.

First form partial solutions. Near each `k₀` in K, pick a cutoff function, supported
on the set of k such that `s k` lies in the neighborhood on which we can use the
deformation for `s k₀`. Use that deformation with time depending on k according
to the cutoff, otherwise the identity. This is a mapping depending on k which satisfies
everything near the whole graph except it needn't retract into good points everywhere.
It does so near `(k₀, s k₀)`, where cutoff = 1.

Then compose such mappings for enough choices of `k₀` (we're using compactness).
This works because we're fixing good points. In particular the graph is fixed (so the
mapping's output stays in an allowed neighborhood for the next mapping, as long as
we're close enough to the graph).
-/

variable {K Z A : Type*} [TopologicalSpace K] [TopologicalSpace Z]

/-- Assemble local deformations preserving `proj` and fixing `good`.
They need not commute on overlaps. We use cutoffs only on the compact
parameter space. -/
theorem patch_near [CompactSpace K] [T2Space K]
    (s : K → Z) (hs : Continuous s) (proj : Z → A) (good : Z → Prop)
    (hgs : ∀ k, good (s k))
    (loc : ∀ k, ∃ h : ℝ × Z → Z,
      ∀ᶠ z in 𝓝 (s k), h (0, z) = z ∧ good (h (1, z)) ∧
        ∀ t ∈ Icc (0:ℝ) 1, ContinuousAt h (t, z) ∧ proj (h (t, z)) = proj z ∧
          (good z → h (t, z) = z)) :
    ∃ h : K × Z → Z, ∀ k, ∀ᶠ p in 𝓝 (k, s k),
      ContinuousAt h p ∧ proj (h p) = proj p.2 ∧
      (good p.2 → h p = p.2) ∧ good (h p) := by
  classical
  let Ready (a : Set K) := ∃ h : K × Z → Z, ∀ k, ∀ᶠ p in 𝓝 (k, s k),
      ContinuousAt h p ∧ proj (h p) = proj p.2 ∧
      (good p.2 → h p = p.2) ∧ (k ∈ a → good (h p))
  suffices Ready univ by simpa [Ready] using this
  refine isCompact_univ.induction_on ?_ ?_ ?_ ?_
  · exact ⟨Prod.snd, fun _ => Eventually.of_forall
      fun _ => ⟨continuous_snd.continuousAt, rfl, fun _ => rfl, False.elim⟩⟩
  · rintro a b hab ⟨h, hh⟩
    exact ⟨h, fun k => (hh k).mono fun p hp =>
      ⟨hp.1, hp.2.1, hp.2.2.1, fun hk => hp.2.2.2 (hab hk)⟩⟩
  · rintro a b ⟨f, hf⟩ ⟨g, hg⟩
    let e (p : K × Z) := (p.1, f p)
    refine ⟨g ∘ e, fun k => ?_⟩
    have he : Tendsto e (𝓝 (k, s k)) (𝓝 (k, s k)) := by
      have hf0 := (hf k).self_of_nhds
      exact (continuous_fst.tendsto (k, s k)).prodMk_nhds
        (by simpa [hf0.2.2.1 (hgs k)] using hf0.1.tendsto)
    filter_upwards [hf k, he.eventually (hg k)] with p fp gp
    refine ⟨gp.1.comp (continuousAt_fst.prodMk fp.1),
      gp.2.1.trans fp.2.1, fun hp => ?_, fun hk => ?_⟩
    · have hfp := fp.2.2.1 hp
      exact (gp.2.2.1 (show good (f p) by rwa [hfp])).trans hfp
    · rcases hk with hk|hk
      · have hfp := fp.2.2.2 hk
        rwa [Function.comp_apply, gp.2.2.1 hfp]
      · exact gp.2.2.2 hk
  · intro x _
    obtain ⟨h, hh⟩ := loc x
    obtain ⟨U, hUsub, hU, hxU⟩ := mem_nhds_iff.mp hh
    obtain ⟨B, hxB, hBc, hBU⟩ :=
      exists_mem_nhds_isClosed_subset (hs.continuousAt (x := x) (hU.mem_nhds hxU))
    obtain ⟨C, hxC, hCc, hCB⟩ :=
      exists_mem_nhds_isClosed_subset (interior_mem_nhds.mpr hxB)
    obtain ⟨φ, hφ0, hφ1, hφ⟩ := exists_continuous_zero_one_of_isClosed
      (isOpen_interior (s := B)).isClosed_compl hCc
      (Set.disjoint_left.mpr fun _ hx hxC => hx (hCB hxC))
    let f (p : K × Z) := if φ p.1 = 0 then p.2 else h (φ p.1, p.2)
    refine ⟨interior C, mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.mpr hxC),
      f, fun k => ?_⟩
    by_cases hk : k ∈ B
    · let g (p : K × Z) := (φ p.1, p.2)
      have hg : Continuous g := (φ.continuous.comp continuous_fst).prodMk continuous_snd
      have her : f =ᶠ[𝓝 (k, s k)] h ∘ g := by
        filter_upwards [(continuous_snd.tendsto (k, s k)).eventually
          (eventually_mem_set.mpr (hU.mem_nhds (hBU hk)))] with p hp
        dsimp [f, g]
        split
        · next h0 => rw [h0, (hUsub hp).1]
        · rfl
      have ht : ∀ᶠ a in 𝓝 k, k ∈ interior C → φ a = 1 :=
        eventually_imp_distrib_left.mpr fun hkC =>
          (eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp hkC)).mono fun _ hx => hφ1 hx
      filter_upwards [her.eventuallyEq_nhds, (continuous_snd.tendsto (k, s k)).eventually
          (eventually_mem_set.mpr (hU.mem_nhds (hBU hk))),
        (continuous_fst.tendsto (k, s k)).eventually ht] with p hp zp tp
      obtain ⟨hc, hpr, hfix⟩ := (hUsub zp).2.2 _ (hφ p.1)
      change ContinuousAt h (g p) at hc
      refine ⟨(hc.comp hg.continuousAt).congr hp.symm, ?_⟩
      rw [hp.eq_of_nhds]
      refine ⟨hpr, hfix, fun hkC => ?_⟩
      change good (h (φ p.1, p.2))
      rw [tp hkC]
      exact (hUsub zp).2.1
    · have her : f =ᶠ[𝓝 (k, s k)] Prod.snd := by
        filter_upwards [(continuous_fst.tendsto (k, s k)).eventually
          (eventually_mem_set.mpr (hBc.isOpen_compl.mem_nhds hk))] with p hp
        have h0 : φ p.1 = 0 := hφ0 (fun h => hp (interior_subset h))
        simp [f, h0]
      filter_upwards [her.eventuallyEq_nhds] with p hp
      refine ⟨continuousAt_snd.congr hp.symm, ?_⟩
      rw [hp.eq_of_nhds]
      exact ⟨rfl, fun _ => rfl, fun hkC =>
        (hk (interior_subset (hCB (interior_subset hkC)))).elim⟩

end

section

/-!
## Localizing retractions at regular solutions

"HasRegularLift" = has a lift (choice of representative in X) which is in U, solves the equation
(with both kinds of stabilization), and is regular. At every good point we can supply
the local deformation retraction required by the topological lemma: choose continuous
local representatives, then use regularity and the implicit function theorem.
-/

namespace LiftProblem

variable {I X Y R Q : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup R] [NormedSpace ℝ R] [TopologicalSpace Q]
variable (P : LiftProblem I X Y R Q)

variable {J S : Type} [Fintype J] [Fintype S]

@[expose]
def desc (u : X × (J → R) × (S → ℝ)) :=
  (P.proj u.1, u.2)

omit [Fintype J] [Fintype S] in
theorem continuous_desc : Continuous (P.desc (J := J) (S := S)) :=
  (P.continuous_projection.comp continuous_fst).prodMk continuous_snd

@[expose]
def HasRegularLift (l : J → I) (m : S → I) (z : Q × (J → R) × (S → ℝ)) : Prop :=
  ∃ u, u.1 ∈ P.U ∧ P.desc u = z ∧ P.full l m u = 0 ∧ P.Regular l m u

theorem zero_of_good {l : J → I} {m : S → I} {u}
    (hu : u.1 ∈ P.U) (h : P.HasRegularLift l m (P.desc u)) : P.full l m u = 0 := by
  rcases u with ⟨x, v⟩
  obtain ⟨⟨y, w⟩, hy, e, e0, -⟩ := h
  obtain ⟨e, rfl⟩ := Prod.mk.inj e
  obtain ⟨L, hL, hP⟩ := P.travels l y x hy hu e
  simpa [full, map_add, hL, hP] using congrArg L e0

variable [CompleteSpace X] [CompleteSpace Y] [CompleteSpace R]

theorem local_retract {l : J → I} {m : S → I} {z} (hz : P.HasRegularLift l m z) :
    ∃ h : ℝ × (Q × (J → R) × (S → ℝ)) → (Q × (J → R) × (S → ℝ)),
    ∀ᶠ y in 𝓝 z, h (0, y) = y ∧ P.HasRegularLift l m (h (1, y)) ∧
      ∀ t ∈ Icc (0:ℝ) 1, ContinuousAt h (t, y) ∧
        (h (t, y)).2.1 = y.2.1 ∧ (P.HasRegularLift l m y → h (t, y) = y) := by
  obtain ⟨u, hu, rfl, h0, hr⟩ := hz
  obtain ⟨c, hc⟩ := local_correct (P.full_smooth l m).contDiffAt h0 Along hr
  have hcc := hc.self_of_nhds
  obtain ⟨g, hgu, hg⟩ := P.lifts u.1 hu
  let e (y : Q × (J → R) × (S → ℝ)) := (g y.1, y.2)
  have he : Tendsto e (𝓝 (P.desc u)) (𝓝 u) :=
    (show Tendsto g _ (𝓝 u.1) by simpa only [desc, hgu] using hg.self_of_nhds.1.tendsto).comp
      (continuous_fst.tendsto (P.desc u))
      |>.prodMk_nhds (continuous_snd.tendsto (P.desc u))
  let F (t : ℝ) y := e y + t • Along (c (e y))
  refine ⟨fun p : ℝ × _ => P.desc (F p.1 p.2), ?_⟩
  have ht : Tendsto (F 1) (𝓝 (P.desc u)) (𝓝 u) := by
    simpa [F, hcc.2.2 h0] using he.add
      ((Along.continuous.tendsto (c u)).comp (hcc.1.tendsto.comp he))
  have ev : ∀ᶠ p in 𝓝 u, p.1 ∈ P.U :=
    (continuous_fst.tendsto u).eventually (eventually_mem_set.mpr (P.open_domain.mem_nhds hu))
  filter_upwards [he.eventually hc, he.eventually ev, ht.eventually ev,
    ht.eventually (P.regular_near hr), (continuous_fst.tendsto (P.desc u)).eventually hg]
    with y hce hU hU' hr' hg'
  have hy : P.desc (e y) = y := Prod.ext hg'.2 rfl
  refine ⟨by simp [F, hy],
    ⟨F 1 y, hU', rfl, by simpa [F] using hce.2.1, hr'⟩, fun t _ => ?_⟩
  have ec : ContinuousAt e y :=
    (hg'.1.comp continuousAt_fst).prodMk continuousAt_snd
  refine ⟨?_, ?_, fun hGood => ?_⟩
  · let g0 y := Along (J := J) (R := R) (c (e y))
    have cg0 : ContinuousAt g0 (t, y).2 :=
      (Along.continuous.continuousAt.comp hce.1).comp ec
    change ContinuousAt e (t, y).2 at ec
    exact P.continuous_desc.continuousAt.comp
      ((ec.comp continuousAt_snd).add
        (continuousAt_fst.smul (cg0.comp continuousAt_snd)))
  · simp [desc, F, Along, e]
  · have h0' := P.zero_of_good hU (hy.symm ▸ hGood)
    simp [F, hce.2.2 h0', hy]

end LiftProblem

end

section

/-!
## Finite approximation of vectors in a normed space
-/

theorem finite_approx {K V : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (v : C(K, V))
    {D : Set V} (hD : Dense D) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : Type) (_ : Fintype N) (r : N → V) (w : C(K, N → ℝ)),
      (∀ i, r i ∈ D) ∧
      ∀ k, dist (∑ i, w k i • r i) (v k) < ε ∧ (v k = 0 → w k = 0) := by
  classical
  let U (i : D) := Metric.ball i.val ε
  have hU : range v ⊆ ⋃ i, U i := by
    intro x _
    obtain ⟨y, hy, h⟩ := hD.exists_dist_lt x hε
    exact mem_iUnion.mpr ⟨⟨y, hy⟩, h⟩
  obtain ⟨s, hs⟩ := (isCompact_range v.continuous).elim_finite_subcover U
    (fun _ => Metric.isOpen_ball) hU
  let r (i : s) := i.val.val
  let A : (s → ℝ) →ₗ[ℝ] V := ∑ i, (LinearMap.proj i).smulRight (r i)
  let t k := A ⁻¹' Metric.ball (v k) ε ∩ {w | v k = 0 → w = 0}
  have hcv (k : K) : Convex ℝ (t k) := by
    refine ((convex_ball ..).linear_preimage A).inter ?_
    intro w hw z hz a b _ _ _ hv
    simp [hw hv, hz hv]
  have loc (k : K) : ∃ w, ∀ᶠ j in 𝓝 k, w ∈ t j := by
    by_cases h : v k = 0
    · refine ⟨0, ?_⟩
      filter_upwards [(v.continuous.tendsto k).eventually
        (eventually_mem_set.mpr (Metric.ball_mem_nhds (v k) hε))] with j hj
      exact ⟨by
        change A 0 ∈ Metric.ball (v j) ε
        rw [map_zero, ← h]
        exact Metric.mem_ball'.mpr hj, fun _ => rfl⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp (hs (mem_range_self k))
      obtain ⟨hi, hu⟩ := mem_iUnion.mp hi
      let w : s → ℝ := Pi.single (⟨i, hi⟩ : s) (1 : ℝ)
      have hw : A w = i.val := by
        simp [A, w, Pi.single_apply, r]
      refine ⟨w, ?_⟩
      filter_upwards [(v.continuous.tendsto k).eventually (eventually_mem_set.mpr
        ((Metric.isOpen_ball.inter isClosed_singleton.isOpen_compl (X := V)).mem_nhds ⟨hu, h⟩))]
        with j hj
      refine ⟨?_, fun he => (hj.2 he).elim⟩
      change A w ∈ Metric.ball (v j) ε
      rw [hw]
      exact Metric.mem_ball'.mpr hj.1
  obtain ⟨w, hw⟩ := exists_continuous_forall_mem_convex_of_local_const hcv loc
  refine ⟨s, inferInstance, r, w, fun i => i.val.prop, fun k => ⟨?_, (hw k).2⟩⟩
  simpa [A] using Metric.mem_ball.mp (hw k).1

end

section

/-!
## Finite correction near the scalar lift

Combine:

* `lift_rough` produces a lift of the family to rough-stabilized solutions;
  `v k` is its vector of rough scalar parameters at `k : K`.
* `regular_cover` lets us add real stabilization parameters (initially equal to 0) so
  that we have a family in good points, `z`.
* `patch_near` gives `h`, a continuous retraction near the graph of `z`.
* We uniformly approximate `v` by a finite linear combination of fixed scalar vectors
  (in D) with continuous real coefficients, the coefficients being zero wherever v is
  zero. Replace v by this approximation (in z), then apply h. Thus we have a family
  of solutions whose rough parameters have the desired finite form.
-/

namespace LiftProblem

variable {I X Y R Q : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup R] [NormedSpace ℝ R] [TopologicalSpace Q]
variable (P : LiftProblem I X Y R Q)

variable [CompleteSpace X] [CompleteSpace Y] [CompleteSpace R]

theorem compact_fill {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (e : C(K, Q)) (he : ∀ k, e k ∈ P.proj '' P.U) :
    ∃ (J S N : Type) (_ : Fintype J) (_ : Fintype S) (_ : Fintype N)
      (l : J → I) (m : S → I) (r : N → J → R)
      (w : C(K, N → ℝ)) (d : C(K, Q × (J → R) × (S → ℝ))),
      (∀ n j, r n j ∈ P.D) ∧
      ∀ k,
        P.HasRegularLift l m (d k) ∧ (d k).2.1 = ∑ i, w k i • r i ∧
        ((∃ x ∈ P.U, P.proj x = e k ∧ P.f x = 0) → w k = 0 ∧ d k = (e k, 0, 0)) := by
  obtain ⟨J, hJ, l, v, hv⟩ := P.lift_rough e he
  obtain ⟨S, hS, m, hm⟩ := P.regular_cover l
    (isCompact_range (e.continuous.prodMk v.continuous))
    (by rintro _ ⟨k, rfl⟩; exact he k)
  let z (k : K) := (e k, v k, (0 : S → ℝ))
  have hzg (k : K) : P.HasRegularLift l m (z k) := by
    obtain ⟨x, hx, hxk, hr⟩ := hm _ (mem_range_self k)
    change P.proj x = e k at hxk
    exact ⟨(x, v k, 0), hx, Prod.ext hxk rfl,
      by simp [full, (hv k x hx hxk).1], hr⟩
  obtain ⟨h, hh⟩ := patch_near z (by unfold z; fun_prop) (fun p => p.2.1)
    _ hzg (fun k => P.local_retract (hzg k))
  let OK p := ContinuousAt h p ∧ (h p).2.1 = p.2.2.1 ∧
    (P.HasRegularLift l m p.2 → h p = p.2) ∧ P.HasRegularLift l m (h p)
  let a (k : K) (s : J → R) := (k, e k, s, (0 : S → ℝ))
  let b (p : K × (J → R)) := a p.1 (v p.1 + p.2)
  have hu : univ ×ˢ {(0 : J → R)} ⊆ interior (b ⁻¹' {p | OK p}) := by
    rintro ⟨k, d⟩ ⟨-, hd : d = 0⟩
    subst d
    rw [mem_interior_iff_mem_nhds]
    have cb : Continuous b := by unfold b a; fun_prop
    refine (cb.tendsto (k, 0)) (show {p | OK p} ∈ 𝓝 (b (k, 0)) from ?_)
    simp only [b, a, add_zero]
    exact hh k
  obtain ⟨_, V, _, ho, hK, h0, hprod⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton isOpen_interior hu
  obtain ⟨ε, hε, hV⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds (h0 (mem_singleton _)))
  obtain ⟨N, hN, r, w, hr, hw⟩ := finite_approx v
    (dense_pi univ (fun (_:J) _ => P.dense)) hε
  let v' k := ∑ i, w k i • r i
  let p k := a k (v' k)
  have hp (k : K) : OK (p k) := by
    have hb : OK (b (k, v' k - v k)) :=
      show (k, v' k - v k) ∈ b ⁻¹' {p | OK p} from interior_subset (@hprod (k, v' k - v k)
      ⟨hK (mem_univ k), hV (by simpa [Metric.mem_ball, dist_eq_norm, v'] using (hw k).1)⟩)
    simpa [b, p] using hb
  have cp : Continuous p := by unfold p a v'; fun_prop
  have chp : Continuous (h ∘ p) :=
    continuous_iff_continuousAt.mpr fun k => (hp k).1.comp cp.continuousAt
  refine ⟨J, S, N, hJ, hS, hN, l, m, r, w, ⟨h ∘ p, chp⟩,
    fun n j => hr n j (mem_univ _), fun k => ⟨(hp k).2.2.2, (hp k).2.1, ?_⟩⟩
  rintro ⟨x, hx, hxk, h0⟩
  have hz := (hv k x hx hxk).2 h0
  have hw0 := (hw k).2 hz
  have hp0 : (p k).2 = z k := by simp [p, a, v', z, hz, hw0]
  exact ⟨hw0, ((hp k).2.2.1 (hp0.symm ▸ hzg k)).trans
    (hp0.trans (by simp [z, hz]))⟩

end LiftProblem

end

section

/-!
## Compact filling in finite stabilizations

Finally, probes are closed (on U) under multiplication by D, so the solutions
from `compact_fill` can be rewritten using more probes but only real parameters.
Regularity is preserved since it did not require directions coming from varying the
rough parameters (`split_fin`).
-/

namespace LiftProblem

variable {I X Y R Q : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup R] [NormedSpace ℝ R] [TopologicalSpace Q]
variable (P : LiftProblem I X Y R Q)

variable {J S W : Type} [Fintype J] [Fintype S] [Fintype W]

theorem split_fin (l : J → I) (m : S → I) (v : J → R)
    (ms : W → I)
    (L : (S → ℝ) →L[ℝ] (W → ℝ)) (c : W → ℝ)
    (eq : ∀ x ∈ P.U, ∀ w, P.fin ms x (L w + c) = P.full l m (x, v, w))
    (x : X) (hx : x ∈ P.U) (w : S → ℝ)
    (hr : P.Regular l m (x, v, w)) :
    SplitSurjective (fderiv ℝ (Function.uncurry (P.fin ms)) (x, L w + c)) := by
  let A := ContinuousLinearMap.prod (ContinuousLinearMap.fst ℝ X (S → ℝ))
    (L ∘L .snd ..)
  let p := (x, w)
  have hEq : (fun p : X × (S → ℝ) => P.fin ms p.1 (L p.2 + c))
      =ᶠ[𝓝 p] (fun p => P.full l m (p.1, v, p.2)) := by
    filter_upwards [(continuous_fst.tendsto p).eventually
      (eventually_mem_set.mpr (P.open_domain.mem_nhds hx))] with q hq
    exact eq _ hq _
  have d1 : HasFDerivAt (fun q => (q.1, L q.2 + c)) A p :=
    hasFDerivAt_fst.prodMk ((L.hasFDerivAt.comp _ hasFDerivAt_snd).add_const _)
  have d2 : HasFDerivAt (fun q => (q.1, v, q.2)) Along p :=
    hasFDerivAt_fst.prodMk ((hasFDerivAt_const _ _).prodMk hasFDerivAt_snd)
  have d3 := ((P.smooth_fin ms).differentiable one_ne_zero _).hasFDerivAt.comp p d1
  have d4 := ((P.full_smooth l m).differentiable one_ne_zero _).hasFDerivAt.comp p d2
  have deq := d3.unique (d4.congr_of_eventuallyEq hEq)
  exact SplitSurjective.larger hr A (fun dx => DFunLike.congr_fun deq dx)

variable [CompleteSpace X] [CompleteSpace Y] [CompleteSpace R]

/-- Fill a compact family by regular zeros of a finite stabilization,
agreeing on the solutions of the original equation. -/
theorem lift {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (e : C(K, Q)) (he : ∀ k, e k ∈ P.proj '' P.U) :
    ∃ (W : Type) (_ : Fintype W) (ms : W → I) (d : C(K, Q × (W → ℝ))),
    ∀ k,
      (∃ x ∈ P.U, P.proj x = (d k).1 ∧ P.fin ms x (d k).2 = 0 ∧
        SplitSurjective (fderiv ℝ (Function.uncurry (P.fin ms)) (x, (d k).2))) ∧
      ((∃ x ∈ P.U, P.proj x = e k ∧ P.f x = 0) → d k = (e k, 0)) := by
  obtain ⟨J, S, N, hJ, hS, hN, l, m, r, w, d, hr, hd⟩ := P.compact_fill e he
  choose mi hmi using fun j n => P.times (l j) (r n j) (hr n j)
  let ms : ((J × N) ⊕ S) → I := Sum.elim (Function.uncurry mi) m
  let L : (S → ℝ) →L[ℝ] (((J × N) ⊕ S) → ℝ) :=
    .pi (Sum.elim (fun _ => 0) (fun i => .proj i))
  let T : (N → ℝ) →L[ℝ] (((J × N) ⊕ S) → ℝ) :=
    .pi (Sum.elim (fun jn => .proj jn.2) (fun _ => 0))
  let e' k := ((d k).1, L (d k).2.2 + T (w k))
  have ce' : Continuous e' := by unfold e'; fun_prop
  refine ⟨_, inferInstance, ms, ⟨e', ce'⟩, fun k => ?_⟩
  have eq (x : X) (hx : x ∈ P.U) (u : S → ℝ) :
      P.fin ms x (L u + T (w k)) = P.full l m (x, (d k).2.1, u) := by
    have hmi' (j n) := hmi j n x hx
    simp [fin, ms, L, T, Fintype.sum_sum_type, Fintype.sum_prod_type, full, rough,
      (hd k).2.1, Finset.sum_apply, Function.uncurry, hmi', add_assoc]
  obtain ⟨⟨x, v⟩, hx, heq, h0, hr⟩ := (hd k).1
  replace heq : P.proj x = (d k).1 ∧ v = (d k).2 :=
    ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
  obtain ⟨hp, rfl⟩ := heq
  refine ⟨⟨x, hx, hp, (eq x hx _).trans h0,
    P.split_fin l m _ ms L _ eq x hx _ hr⟩, fun h => ?_⟩
  obtain ⟨hw, hd⟩ := (hd k).2.2 h
  change e' k = _
  simp [e', hw, hd]

end LiftProblem

end

end Yamabe.Continuation.StratumInduction.Lifting

end

end

end OAI
