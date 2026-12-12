module

public import OAI.Yamabe.TorusCap.EulerProblem
public import OAI.Yamabe.Degree.AbsoluteCount
public import OAI.Yamabe.TorusCap.EulerComparisonPartial
public import OAI.Yamabe.TorusCap.EulerComparisonTransport
import OAI.Yamabe.Degree.IsolatingZeros
import OAI.Yamabe.Degree.UpperCompactness
import OAI.Yamabe.Gauge.OrbitSpace
import OAI.Yamabe.Gauge.Slice
import OAI.Yamabe.Degree.Linearization
import OAI.Yamabe.Degree.SignedDegree
import OAI.Yamabe.Degree.CokernelSpanning
import OAI.Yamabe.Degree.TransversePaths
import OAI.Yamabe.Degree.PathInvariance

/-!
# Euler law

For the finite-dimensional flag case, use compactness to lift
a deformation from downstairs, then choose the extra equation
conveniently. The explicit section on the flag manifold now
ensures regularity in flag directions and computes the degree
multiplier.
-/

namespace OAI

set_option autoImplicit false

noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace Yamabe.TorusCap.EulerDegree

open Yamabe.Gauge Yamabe.Degree Yamabe.Manifolds

variable {G H X Y V : Type}
    [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
    [Group H] [TopologicalSpace H] [Space H] [LieGroup H]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {η : H →G G}
    {a : AffineAction G X} {b : SmoothRepresentation G Y} {σ : SmoothRepresentation H V}
    {f : X → Y} {r : X → V}
    {S : Set X} {N : ℕ}

section

/-!
## Compactness after flagging

H\G compact implies that upstairs quotient maps properly to
downstairs quotient. Thus after adding any row we have an upstairs
island over the downstairs island (also for families).
-/

variable {P : Type} [TopologicalSpace P] {t : P}
    {F : P → X → Y} {R : P → X → V} {L : P → Set X}

variable (e : EulerProblem η σ N)
include e

omit [CompleteSpace X] [CompleteSpace V] in
private theorem upper_fiber (w : a.OrbitSpace) :
    UpperCompact (fun z => (a.pull η).orbitProjection '' {x | a.orbitProjection x = z}) w := by
  let fiber (z) := (a.pull η).orbitProjection '' {x | a.orbitProjection x = z}
  obtain ⟨x, rfl⟩ := a.surjective_q w
  suffices hu : UpperCompact (fun y => fiber (a.orbitProjection y)) x from
    ⟨hu.1, fun V ho hv =>
      a.isOpenMap_q.nhds_le x (hu.2 V ho hv)⟩
  -- This family is the continuous image of a constant family.
  obtain ⟨C, hc, cover⟩ := e.cocompact
  let reps (y g) := (a.pull η).orbitProjection (a.act g y)
  have hr : Continuous (Function.uncurry reps) :=
    (a.pull η).continuous_q.comp (a.continuous_act.comp continuous_swap)
  apply ((UpperCompact.const x hc).image (f := reps) (fun _ _ => hr.continuousAt)).congr
  refine Eventually.of_forall fun y => Subset.antisymm ?_ ?_
  · rintro _ ⟨g, _, rfl⟩
    exact ⟨_, a.q_act g y, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨g, rfl⟩ := a.q_eq_q.mp (Eq.symm hz)
    obtain ⟨j, k, hk, rfl⟩ := cover g
    exact ⟨k, hk, (a.pull η).q_eq_q.mpr ⟨j, (a.mul_act _ _ _).symm⟩⟩

omit [CompleteSpace X] [CompleteSpace V] in
private theorem upper (h : UpperCompact (fun u => a.orbitProjection '' L u) t)
    (hs : a.Stable (L t)) :
    UpperCompact (fun u => (a.pull η).orbitProjection '' L u) t := by
  let fiber (z) := (a.pull η).orbitProjection '' {x | a.orbitProjection x = z}
  let lifted (u) := ⋃ z ∈ a.orbitProjection '' (L u), fiber z
  have hu : UpperCompact lifted t := h.bind fun z _ => upper_fiber e z
  have sub (u) : (a.pull η).orbitProjection '' L u ⊆ lifted u := by
    rintro _ ⟨x, hx, rfl⟩
    exact mem_biUnion (mem_image_of_mem _ hx) ⟨x, rfl, rfl⟩
  have eq : (a.pull η).orbitProjection '' L t = lifted t := by
    refine (sub t).antisymm (iUnion₂_subset fun z hz => ?_)
    rintro _ ⟨x, rfl, rfl⟩
    exact ⟨x, by rw [← hs.preimage_image]; exact hz, rfl⟩
  exact ⟨(congrArg IsCompact eq).mpr hu.1, fun W ho hw =>
    (hu.2 W ho (eq ▸ hw)).mono fun u => (sub u).trans⟩

omit [CompleteSpace X] [CompleteSpace V] in
theorem flag_compact (hc : IsCompact (a.orbitProjection '' S)) (hs : a.Stable S) :
    IsCompact ((a.pull η).orbitProjection '' S) :=
  (upper (L := fun _ => S) e (UpperCompact.const (0 : ℝ) hc) hs).1

omit [NormedSpace ℝ Y] [CompleteSpace Y] [CompleteSpace X] [CompleteSpace V] in
theorem isolatedFamilyAt_flag (h : IsolatedFamilyAt a F L t)
    (d : ∀ u, Row η a σ (R u)) (hc : Continuous (Function.uncurry R)) :
    IsolatedFamilyAt (a.pull η) (fun u => stack (F u) (R u))
      (fun u => zeros (R u) (L u)) t := by
  have hu := upperCompact_zeros (fun u => (d u).equivariant) hc
    (upper e h.upper h.stable)
  refine
    { stable := ?_
      zero := fun x hx => stack_zero.mpr ⟨h.zero x hx.1, hx.2⟩
      free := fun x hx => (h.free x hx.1).pull η e.embed.injective
      compact := hu.1
      isolated := ?_
      isol_joint := ?_
      upper := hu }
  · intro j x hx
    exact ⟨h.stable (η j) hx.1, ((d t).equivariant j x).trans
      ((congrArg (σ.lin j) hx.2).trans (map_zero _))⟩
  · intro x hx
    refine (h.isolated x hx.1).mono fun _ hy hz => ?_
    exact ⟨hy (stack_zero.mp hz).1, (stack_zero.mp hz).2⟩
  · intro x hx
    refine (h.isol_joint x hx.1).mono fun _ hy hz => ?_
    exact ⟨hy (stack_zero.mp hz).1, (stack_zero.mp hz).2⟩

omit [NormedSpace ℝ Y] [CompleteSpace Y] [CompleteSpace X] [CompleteSpace V] in
theorem isolatedLocus_flag (h : IsolatedLocus a f S) (d : Row η a σ r) :
    IsolatedLocus (a.pull η) (stack f r) (zeros r S) :=
  (isolatedFamilyAt_flag e (h.const (0 : ℝ)) (R := fun _ => r) (fun _ => d)
    (d.smooth.continuous.comp continuous_snd)).toIsolatedLocus

omit e [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedSpace ℝ Y] [CompleteSpace
    Y] [NormedSpace ℝ V] [CompleteSpace V] in
public theorem zeros_stack : zeros (stack f r) S = zeros r (zeros f S) :=
  Set.ext fun _ => (and_congr Iff.rfl stack_zero).trans and_assoc.symm

end

section

/-!
## Rows realizing the Euler section

If on each orbit in S, in some choice of base point, the added row
is exactly the model section, its zero set is positively transverse
in vertical directions. More precisely:
* the vertical derivative at every zero is a positive identification
  of the gauge quotient with V, in the sense of `Rotate`;
* on each orbit there are exactly N zeros up to the new gauge group.
-/

/-- On each orbit, in some gauge, our row is the model section. -/
def Realizes (e : EulerProblem η σ N) (a : AffineAction G X)
    (r : X → V) (S : Set X) : Prop :=
  ∀ x ∈ S, ∃ z, a.orbitProjection z = a.orbitProjection x ∧ ∀ g, r (a.act g z) = e.s g

variable {e : EulerProblem η σ N}

omit [LieGroup G] [CompleteSpace X] in
private theorem act_injective {x : X} (hx : a.Free x) {g k : G}
    (h : a.act g x = a.act k x) : g = k := by
  apply inv_mul_eq_one.mp
  apply hx
  rw [a.mul_act, ← h, a.inv_act_act]

omit [CompleteSpace V] [CompleteSpace X] in
theorem Realizes.covers (hw : Realizes e a r S) (hs : a.Stable S)
    (free : ∀ x ∈ S, a.Free x) :
    Covers (a.pull η) (zeros r S) a S id N := by
  intro x hx
  obtain ⟨z, hzq, hz⟩ := hw x hx
  have hzS : z ∈ S := by
    rw [← hs.preimage_image]
    exact ⟨x, hx, hzq.symm⟩
  -- The model roots enumerate the upstairs orbits.
  let sheet (j : Fin N) := (a.pull η).orbitProjection (a.act (e.root j) z)
  have inj : Function.Injective sheet := by
    intro i j hij
    obtain ⟨h, hh⟩ := (a.pull η).q_eq_q.mp hij.symm
    apply e.unique i j h
    apply act_injective (free z hzS)
    exact ((a.mul_act _ _ _).trans hh).symm
  have : sheets (a.pull η) (zeros r S) a id x = range sheet := by
    apply Subset.antisymm
    · rintro _ ⟨y, ⟨⟨_, hy⟩, e'⟩, rfl⟩
      obtain ⟨g, rfl⟩ := a.q_eq_q.mp (hzq.trans e'.symm)
      obtain ⟨j, h, rfl⟩ := (e.roots g).mp ((hz g).symm.trans hy)
      exact ⟨j, (a.pull η).q_eq_q.mpr ⟨h, (a.mul_act _ _ _).symm⟩⟩
    · rintro _ ⟨j, rfl⟩
      have hz0 := (e.roots (e.root j)).mpr ⟨j, 1, by rw [map_one, one_mul]⟩
      exact ⟨a.act (e.root j) z,
        ⟨⟨hs _ hzS, (hz _).trans hz0⟩, (a.q_act _ _).trans hzq⟩, rfl⟩
  rw [this, ncard_range_of_injective inj]
  exact ⟨finite_range _, by simp⟩

omit [LieGroup H] [CompleteSpace X] [CompleteSpace V] in
private theorem vert_deriv (d : Row η a σ r) (x : X) :
    HasFDerivAt (fun ξ => r (a.act (Lie.exp G ξ) x)) (vert a r x) 0 := by
  have hr : HasFDerivAt r (fderiv ℝ r x) (a.act (Lie.exp G 0) x) := by
    rw [Lie.exp_zero, a.one_act]
    exact (d.smooth.differentiable (by simp) x).hasFDerivAt
  exact hr.comp 0 (a.hasFDerivAt_velocity x)

omit [LieGroup H] [CompleteSpace X] [CompleteSpace V] in
private theorem vert_act (d : Row η a σ r) (h : H) (x : X) (ξ : Lie G) :
    vert a r (a.act (η h) x) (Lie.Ad G (η h) ξ) =
      σ.lin h (vert a r x ξ) := by
  have lhs := vert_deriv d (a.act (η h) x)
  rw [← map_zero (Lie.Ad G (η h))] at lhs
  have rhs := (σ.lin h).hasFDerivAt.comp 0 (vert_deriv d x)
  refine DFunLike.congr_fun ((lhs.comp 0 (Lie.Ad G (η h)).hasFDerivAt).unique
    (rhs.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))) ξ
  simp only [Function.comp_apply, Lie.exp_Ad, ← a.mul_act, inv_mul_cancel_right]
  rw [a.mul_act]
  exact d.equivariant _ _

omit [CompleteSpace X] [CompleteSpace V] in
theorem Realizes.rotate [FiniteDimensional ℝ V] (hw : Realizes e a r S)
    (d : Row η a σ r) (x : X) (hx : x ∈ zeros r S) :
    Rotate η.dLie e.p (vert a r x) := by
  obtain ⟨z, hzq, hz⟩ := hw x hx.1
  obtain ⟨g, rfl⟩ := a.q_eq_q.mp hzq
  obtain ⟨j, h, rfl⟩ := (e.roots g).mp ((hz g).symm.trans hx.2)
  obtain ⟨u, hu, ds⟩ := e.ds j
  obtain ⟨w, hw, coord⟩ := e.sign h
  -- At the unshifted root the vertical derivative is prescribed.
  have vr (ξ) : vert a r (a.act (e.root j) z) ξ = u (e.p ξ) := by
    have : (fun t => r (a.act (Lie.exp G t) (a.act (e.root j) z))) =
        fun t => e.s (Lie.exp G t * e.root j) := by
      funext t
      rw [← a.mul_act, hz]
    rw [← (vert_deriv d _).fderiv, this]
    exact ds ξ
  -- The gauge transform of the derivative also lies in the positive component.
  obtain ⟨q, rot, hq⟩ := rotate_twist e.split hu hw coord
  rw [a.mul_act]
  suffices vert a r (a.act (η h) (a.act (e.root j) z)) = q by rwa [this]
  refine ContinuousLinearMap.ext fun ξ => ?_
  obtain ⟨ξ, rfl⟩ := (Lie.Ad G (η h)).surjective ξ
  rw [vert_act d, vr, hq]

end

section

/-!
## Extending the model section

On finitely many free orbits one can extend the model section to a
smooth row on all of X, equivariant under H. Use a slice near each
orbit to pull back the section and then invariant cutoffs.
-/

variable (e : EulerProblem η σ N)
include e

omit [CompleteSpace V] [CompleteSpace X] in
private theorem at_point (ha : a.Regular) (x : X) (hx : a.Free x)
    (U : Set X) (hU : U ∈ 𝓝 x) (stable : a.Stable U) :
    ∃ r, Row η a σ r ∧
      (∀ g, r (a.act g x) = e.s g) ∧
      (∀ y, y ∉ U → r y = 0) := by
  obtain ⟨B, ⟨c⟩⟩ := ha.has_slice hx
  obtain ⟨φ, φsm, φeq, φ1, _, supp⟩ := Transversality.exists_bump ha hx
    (inter_mem hU (c.isOpen.mem_nhds c.mem))
    (fun g _ h => ⟨stable g h.1, c.stable g h.2⟩)
  refine ⟨fun y => φ y • e.s (c.gauge y), ⟨?_, ?_⟩, ?_, ?_⟩
  · intro h y
    dsimp only
    rw [a.pull_act, φeq, map_smul]
    by_cases hy : y ∈ tsupport φ
    · rw [c.gauge_act _ (supp hy).2, e.equiv]
    · rw [image_eq_zero_of_notMem_tsupport hy, zero_smul, zero_smul]
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ tsupport φ
    · apply φsm.contDiffAt.smul
      exact SmoothAt.contDiffAt (e.sm.comp_smoothAt (c.smooth.smoothAt (c.isOpen.mem_nhds (supp hy).2)))
    · apply (contDiffAt_const (c := (0 : V))).congr_of_eventuallyEq
      exact (notMem_tsupport_iff_eventuallyEq.mp hy).mono fun z hz => by
        change φ z = 0 at hz
        change φ z • _ = 0
        rw [hz, zero_smul]
  · intro g
    dsimp only
    rw [φeq, show φ x = 1 from φ1.self_of_nhds, one_smul,
      c.gauge_act _ c.mem, c.gauge_self, mul_one]
  · intro y hy
    have : y ∉ tsupport φ := fun h => hy (supp h).1
    dsimp only
    rw [image_eq_zero_of_notMem_tsupport this, zero_smul]

omit [CompleteSpace V] [CompleteSpace X] in
theorem exists_realizing (ha : a.Regular)
    (free : ∀ x ∈ S, a.Free x) (fin : (a.orbitProjection '' S).Finite) :
    ∃ r, Row η a σ r ∧ Realizes e a r S := by
  classical
  let Z := a.orbitProjection '' S
  let : Fintype Z := fin.fintype
  choose z zs zq using fun i : Z => i.prop
  have aux (i : Z) :
      ∃ r, Row η a σ r ∧ (∀ g, r (a.act g (z i)) = e.s g) ∧
        ∀ j : Z, j ≠ i → ∀ g, r (a.act g (z j)) = 0 := by
    -- Limit support to avoid all the other orbits.
    have := ha.metrizableSpace
    let C := Z \ {i.val}
    have hc : IsClosed C := fin.sdiff.isClosed
    let U := a.orbitProjection ⁻¹' Cᶜ
    have mem : z i ∈ U := fun h => h.2 (zq i)
    obtain ⟨r, hr, h, h0⟩ := at_point e ha (z i) (free _ (zs i)) U
      ((hc.isOpen_compl.preimage a.continuous_q).mem_nhds mem) (a.stable_preimage _)
    refine ⟨r, hr, h, fun j hj g => h0 _ (fun hmem => hmem ?_)⟩
    rw [a.q_act, zq]
    exact ⟨j.prop, fun h => hj (Subtype.ext h)⟩
  choose r hr h h0 using aux
  refine ⟨fun x => ∑ i, r i x, ⟨?_, ?_⟩, ?_⟩
  · intro k x
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => (hr i).equivariant k x
  · exact ContDiff.sum fun i _ => (hr i).smooth
  · intro x hx
    let i : Z := ⟨a.orbitProjection x, x, hx, rfl⟩
    refine ⟨z i, zq i, fun g => ?_⟩
    dsimp only
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
      (fun j _ hj => h0 j i (Ne.symm hj) g), h]

end

section

/-!
## Euler law

* Arbitrary oriented problem downstairs, arbitrary row upstairs.
* Deform downstairs to a transverse problem, lifting the deformation
  and changing the row at will.
* Only finitely many orbits remain downstairs; choose the row to
  realize the Euler section on them.
* Then apply the regular vertical derivative case.
-/

variable [FiniteDimensional ℝ V]

private def liftDatum (η : H →G G) (p : Lie G →L[ℝ] V) (r : X → V)
    (d : DegreeData a Y) : DegreeData (a.pull η) (Y × V) :=
  ⟨stack d.f r, zeros r d.isolatedSet, liftMarking η p r d.orientation⟩

variable (e : EulerProblem η σ N)
include e

private theorem liftPath
    {F : ℝ → X → Y} {R : ℝ → X → V}
    {L : ℝ → Set X} {O : ∀ t, OrientationField a (F t)}
    (d : ∀ u, Row η a σ (R u))
    (sm : ContDiff ℝ ∞ (Function.uncurry R))
    (h : SmoothPath a b F L O) :
    SmoothPath (a.pull η) (target η b σ) (fun u => stack (F u) (R u))
      (fun u => zeros (R u) (L u)) (fun u => liftMarking η e.p (R u) (O u)) where
  familyAt t ht := by
    refine (h.familyAt t ht).eventually_nhds.mono ?_
    intro u hu
    have hf := hu.self_of_nhds
    exact liftFamily (fun w => flag_fix e (d w)) sm hf
      (hu.mono fun _ hk => hk.equiv)
      (isolatedFamilyAt_flag e hf.toIsolatedFamilyAt d sm.continuous)
      (fun _ hk => hk.1)
  smooth t ht x hx := (h.smooth t ht x hx.1).mono fun _ hk =>
    hk.prodMk sm.contDiffAt

-- Interpolate any two rows along a path downstairs.
private theorem liftLink {D D' : DegreeData a Y} {r' : X → V}
    (d : Row η a σ r) (d' : Row η a σ r')
    (h : HomotopicData a b D D') :
    HomotopicData (a.pull η) (target η b σ)
      (liftDatum η e.p r D) (liftDatum η e.p r' D') := by
  obtain ⟨ds, h0, h1, hp⟩ := h
  let R (t : ℝ) (x : X) := slide (r x) (r' x) t
  have hr (t) : Row η a σ (R t) := d.slide_row d' t
  have hr0 : R 0 = r := funext fun _ => slide_zero _ _
  have hr1 : R 1 = r' := funext fun _ => slide_one _ _
  exact ⟨fun t => liftDatum η e.p (R t) (ds t), by simp only [hr0, h0],
    by simp only [hr1, h1], liftPath e hr (d.smooth_slide d') hp⟩

public theorem flag_law (d : Row η a σ r) :
    Law η e.p a b σ f r S (zeros r S) N := by
  intro o hf
  obtain ⟨D, h, hr⟩ := HomotopicData.mk_exists_regular ⟨f, S, o⟩ hf
  have hv := h.valid_right
  obtain ⟨r', d', model⟩ := exists_realizing e hv.aGood hv.free (hv.finite hr)
  have finallaw : Law η e.p a b σ D.f r' D.isolatedSet (zeros r' D.isolatedSet) N :=
    (flag_fix e d').law
      (isolatedLocus_flag e hv.toIsolatedLocus d') (fun _ h => h.1)
      (model.covers hv.stable hv.free)
      (model.rotate d')
  calc
    _ = degree (a.pull η) (target η b σ) (stack D.f r') (zeros r' D.isolatedSet)
        (liftMarking η e.p r' D.orientation) :=
      (liftLink e d d' h).degree_eq
    _ = N * degree a b D.f D.isolatedSet D.orientation := finallaw D.orientation hv
    _ = N * degree a b f S o := congrArg ((N : ℤ) * ·) h.degree_eq.symm

end

end Yamabe.TorusCap.EulerDegree
end

/-! ## Comparison theorems -/

public section

namespace Yamabe.TorusCap.EulerComparison

open EulerDegree

open Yamabe.Gauge Yamabe.Degree Yamabe.Manifolds
open scoped ContDiff

variable {G H : Type}
    [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
    [Group H] [TopologicalSpace H] [Space H] [LieGroup H]
    {η : H →G G}
    {X Y V : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {a : AffineAction G X} {b : SmoothRepresentation G Y} {σ : SmoothRepresentation H V}
    {f : X → Y} {r : X → V} {A : Set X} {i : ℤ}

section

variable {p : Lie G →L[ℝ] V}

theorem global_fix (d : PartialFixing η p a σ r) (hf : FredholmEquation a b f i) :
    FredholmEquation (a.pull η) ((b.pull η).prod σ) (fun x => (f x, r x)) i :=
  (partial_fix d).liftGlobal hf

theorem positive_iff (d : PartialFixing η p a σ r) (hf : FredholmEquation a b f i) (h : H) :
    PreservesOrientation (a.pull η) ((b.pull η).prod σ) (fun x => (f x, r x)) h ↔
    PreservesOrientation a b f (η h) :=
  (partial_fix d).positive_iff hf h

theorem absDegree?_eq {K K' : Set X}
    (d : PartialFixing η p a σ r) (hf : FredholmEquation a b f i)
    (down : IsolatedLocus a f K) (up : IsolatedLocus (a.pull η) (fun x => (f x, r x)) K')
    (sub : K' ⊆ K)
    (uniq : ∀ x ∈ K', ∀ g, a.act g x ∈ K' → ∃ h, η h = g)
    (sat : ∀ x ∈ K, ∃ g, a.act g x ∈ K')
    (gen : ∀ g, ∃ h, η h ∈ connectedComponent g)
    (seg : ∀ x ∈ K', ∀ t ∈ Set.Icc (0 : ℝ) 1,
      SplitQuot η.dLie ((1-t) • p + t • (fderiv ℝ r x ∘L a.velocity x))) :
    absDegree? (a.pull η) ((b.pull η).prod σ) (fun x => (f x, r x)) K' =
    absDegree? a b f K := by
  have c := partial_fix d
  have law : Law η p a b σ f r K K' 1 :=
    c.law up sub (EulerDegree.covers_one uniq sat)
      (fun x hx => Rotate.of_segment (seg x hx) (c.res x))
  exact (law.absolute c hf gen down up).trans (by cases absDegree? a b f K <;> simp)

end

variable [FiniteDimensional ℝ V]

theorem pull_flag (d : FlagSplit η V) (hf : FredholmEquation a b f i) :
    FredholmEquation (a.pull η) (b.pull η) f (i + Module.finrank ℝ V) :=
  pull_global d hf

variable {N : ℕ}

theorem global_flag (d : EulerProblem η σ N) (hf : FredholmEquation a b f i)
    (req : Equivariant (a.pull η) σ r) (rsm : ContDiff ℝ ∞ r) :
    FredholmEquation (a.pull η) ((b.pull η).prod σ) (fun x => (f x, r x)) i :=
  (flag_fix d ⟨req, rsm⟩).liftGlobal hf

omit [FiniteDimensional ℝ V] [CompleteSpace X] [CompleteSpace V] in
theorem isCompact_flag (d : EulerProblem η σ N)
    (hc : IsCompact (a.orbitProjection '' A)) (ha : a.Stable A) :
    IsCompact ((a.pull η).orbitProjection '' A) :=
  flag_compact d hc ha

omit [FiniteDimensional ℝ V] [NormedSpace ℝ Y] [CompleteSpace Y] [CompleteSpace X] [CompleteSpace
    V] in
theorem isolatedLocus_with_constraint (d : EulerProblem η σ N)
    (req : Equivariant (a.pull η) σ r) (rsm : ContDiff ℝ ∞ r)
    (h : IsolatedLocus a f (zeros f A)) :
    IsolatedLocus (a.pull η) (fun x => (f x, r x))
      (zeros (fun x => (f x, r x)) A) := by
  change IsolatedLocus _ _ (zeros (stack f r) A)
  rw [zeros_stack]
  exact isolatedLocus_flag d h ⟨req, rsm⟩

theorem absDegree?_flag (d : EulerProblem η σ N) (hf : FredholmEquation a b f i)
    (req : Equivariant (a.pull η) σ r) (rsm : ContDiff ℝ ∞ r)
    (h : IsolatedLocus a f (zeros f A)) :
    absDegree? (a.pull η) ((b.pull η).prod σ) (fun x => (f x, r x))
      (zeros (fun x => (f x, r x)) A) =
    (absDegree? a b f (zeros f A)).map (N * ·) := by
  have row : Row η a σ r := ⟨req, rsm⟩
  have gen (g) : ∃ j, η j ∈ connectedComponent g := by
    obtain ⟨j, hj⟩ := d.components g
    exact ⟨j, pathComponent_subset_component g hj⟩
  change absDegree? _ _ _ (zeros (stack f r) A) = _
  rw [zeros_stack]
  exact (flag_law d row).absolute (flag_fix d row) hf gen h (isolatedLocus_flag d h row)

end Yamabe.TorusCap.EulerComparison

end

end OAI
