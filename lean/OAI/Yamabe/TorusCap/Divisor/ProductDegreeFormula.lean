module

public import OAI.Yamabe.TorusCap.DivisorCharacter
public import OAI.Yamabe.TorusCap.Divisor.DegreeTriangle
public import OAI.Yamabe.Gauge.ActionOperations
public import OAI.Yamabe.Degree.AbsoluteCount
import OAI.Yamabe.Degree.AbsoluteDegree
import OAI.Yamabe.Degree.IsolatingZeros
import OAI.Yamabe.Degree.Deformation
import OAI.Yamabe.Degree.CokernelSpanning
import OAI.Yamabe.Degree.TransversePaths
import OAI.Yamabe.Degree.Linearization
import OAI.Yamabe.Gauge.PairIndex
import OAI.Yamabe.Degree.SignedDegree
import OAI.Yamabe.Gauge.PairSegments
import OAI.Yamabe.Degree.FamilyContinuity
import OAI.Yamabe.Degree.FiniteRows
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Topology.LocallyConstant.Basic

namespace OAI

/-!
# Absolute degree of a product of two equivariant factors

We reduce to the regular case by a simultaneous perturbation of f,s,t.
A generic perturbation makes (f,s), (f,t), and (f,s,t) all transverse. The
last of these has index −2 in the case of interest, so has no solutions
after perturbation. Then the divisors are disjoint.
-/

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped Topology ContDiff
open Yamabe.Manifolds Yamabe.Gauge Yamabe.Degree

namespace Yamabe.TorusCap.Divisor

open Function

variable
  {G X Y : Type}
  [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {a : AffineAction G X} {b : SmoothRepresentation G Y} {f : X → Y} {i : ℤ}

/-!
## Comparing orientations when a residual complex line is changed

Appending a complex-valued residual equation with character action doesn't
introduce any orientation monodromy. We need:

1. Orientability is independent of the choice of character and residual.
   By homotopy, it's enough to consider residual=0. In that case rotating
   the last complex coordinate acts trivially on orientations because this
   is a continuous action of a connected group.
2. We can continuously match orientations for different residuals. Here we
   use the link between pairs differing by compact operators.
3. At transverse zeros, if the two residuals differ infinitesimally by a
   nonzero complex factor, the local signs coincide under this matching.
   This is because we can continuously vary this factor to 1.
-/

section

variable {σ τ : G →G Circle} {s t : X → ℂ}

def row (f : X → Y) (s : X → ℂ) : X → Y × ℂ :=
  fun x => (f x, s x)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedSpace ℝ Y] [CompleteSpace
    Y] in
@[local simp] theorem row_zero (f : X → Y) (s : X → ℂ) (x : X) :
    row f s x = 0 ↔ f x = 0 ∧ s x = 0 :=
  Prod.ext_iff

def rowRep (b : SmoothRepresentation G Y) (σ : G →G Circle) : SmoothRepresentation G (Y × ℂ) :=
  b.prod (characterRepresentation σ)

/-- The section for the residual complex line of character `σ`. -/
structure Line (a : AffineAction G X) (σ : G →G Circle) (s : X → ℂ) : Prop where
  equiv : Equivariant a (characterRepresentation σ) s
  sm : ContDiff ℝ ∞ s

omit [LieGroup G] [CompleteSpace X] in
theorem Line.mul (hs : Line a σ s) (ht : Line a τ t) :
    Line a (σ * τ) (s * t) := by
  refine ⟨fun g x => ?_, hs.sm.mul ht.sm⟩
  simp only [Pi.mul_apply, hs.equiv g x, ht.equiv g x, characterRepresentation_lin, SmoothGroupHom.mul_apply,
    Circle.coe_mul]
  exact mul_mul_mul_comm _ _ _ _

theorem Line.shift (hs : Line a σ s) (hf : FredholmEquation a b f i) :
    FredholmEquation a (rowRep b σ) (row f s) (i - 2) := by
  have h := hf.add_row hs.equiv hs.sm
  rw [Complex.finrank_real_complex] at h
  exact h

theorem Line.glob (hs : Line a σ s) (hf : FredholmEquation a b f 2) :
    FredholmEquation a (rowRep b σ) (row f s) 0 :=
  hs.shift hf

/-! ## Independence of orientability -/

def rotated (e : Y ≃L[ℝ] Y) (z : ℂˣ) : (Y × ℂ) ≃L[ℝ] Y × ℂ :=
  e.prodCongr (ContinuousLinearEquiv.smulLeft z)

omit [CompleteSpace Y] in
theorem continuous_rotated (e : Y ≃L[ℝ] Y) :
    Continuous (fun z => (rotated e z).toContinuousLinearMap) :=
  (continuous_const (y := e.toContinuousLinearMap)).prod_mapL ℝ
    ((ContinuousLinearMap.mul ℝ ℂ).continuous.comp Units.continuous_val)

omit [CompleteSpace X] [CompleteSpace Y] in
theorem row_D (hf : ContDiff ℝ ∞ f) (hs : ContDiff ℝ ∞ s)
    (a : AffineAction G X) (x v : X) :
    (linearization a (row f s) x).D v = (fderiv ℝ f x v, fderiv ℝ s x v) :=
  DFunLike.congr_fun (((hf.differentiable (by simp) x).hasFDerivAt.prodMk
    (hs.differentiable (by simp) x).hasFDerivAt).fderiv) v

theorem respects_zero_iff
    (hf : FredholmEquation a b f i) (σ τ : G →G Circle)
    (o : OrientationField a (row f 0)) (x : X) (g : G) :
    InvariantOrientation a (rowRep b σ) (row f 0) o x g ↔ InvariantOrientation a (rowRep b τ) (row f 0) o x g := by
  have hs : Line a σ 0 := ⟨fun _ _ => (map_zero _).symm, contDiff_const⟩
  let P := linearization a (row f 0) x
  let Q := linearization a (row f 0) (a.act g x)
  have hp := (hs.shift hf).fredholm x
  have hq := (hs.shift hf).fredholm (a.act g x)
  let β := rotated (b.lin g)
  have hi (z : ℂˣ) : P.Iso Q (a.lin g) (β z) (Lie.Ad G g) := by
    have h := hf.equiv.iso g x
    refine ⟨h.gauge, fun v => ?_⟩
    dsimp only [P, Q]
    rw [row_D hf.sm hs.sm, row_D hf.sm hs.sm]
    refine Prod.ext (h.eqn v) ?_
    change fderiv ℝ (0 : X → ℂ) _ _ = (z : ℂ) * fderiv ℝ (0 : X → ℂ) _ _
    simp
  let H z := P.isoTransport Q (a.lin g) (β z) (Lie.Ad G g) (o x)
  have hH : IsLocallyConstant H := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro z
    have hl : PairOrientationLimit (𝓝 z) (fun _ => Q) H Q (H z) :=
      (pairOrientationLimit_const hp (𝓝 z) (o x)).imap (hi z) (.of_forall hi)
        tendsto_const_nhds (continuous_rotated _).continuousAt tendsto_const_nhds
    simpa using hl.eventually_eq_iff (pairOrientationLimit_const hq (𝓝 z) (H z))
  have he (χ : G →G Circle) : (rowRep b χ).lin g = β (Circle.toUnits (χ g)) := by
    ext <;> rfl
  unfold InvariantOrientation
  rw [he σ, he τ]
  exact eq_iff_iff.mp (congrArg (fun y => y = o (a.act g x))
    (hH.apply_eq_of_preconnectedSpace _ _))

theorem orientable_zero (hf : FredholmEquation a b f i) (hs : Line a σ s) :
    Orientable a (rowRep b σ) (row f s) ↔ Orientable a (rowRep b σ) (row f 0) := by
  have h (r : ℝ) : Line a σ (r • s) := by
    refine ⟨fun g x => ?_, contDiff_const.smul hs.sm⟩
    simp only [Pi.smul_apply, hs.equiv g x, map_smul]
  have hc : ContDiff ℝ ∞ (Function.uncurry (fun r : ℝ => row f (r • s))) :=
    (hf.sm.comp contDiff_snd).prodMk (contDiff_fst.smul (hs.sm.comp contDiff_snd))
  simpa only [one_smul, zero_smul] using
    family_orientable (fun r => (h r).shift hf)
      (fun _ _ => .of_contDiffAt hc.contDiffAt) 1 0

theorem orientable_iff (hf : FredholmEquation a b f i) (hs : Line a σ s) (ht : Line a τ t) :
    Orientable a (rowRep b σ) (row f s) ↔
      Orientable a (rowRep b τ) (row f t) := by
  rw [orientable_zero hf hs, orientable_zero hf ht]
  unfold Orientable PreservesOrientation
  simp_rw [respects_zero_iff hf σ τ]

/-! ## Matching the signs -/

section Linear

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

omit [CompleteSpace X] [CompleteSpace Y] [CompleteSpace Z] in
/-- Two linearizations differing only in the residual line row are near. -/
theorem near_row (P Q : OperatorPair Z X (Y × ℂ))
    (hl : P.L = Q.L) (hd : ∀ v, (P.D v).1 = (Q.D v).1) :
    P.AgreeModuloCompact Q := by
  have h : IsCompactOperator (id : ℂ → ℂ) := isCompactOperator_id
  let p := ContinuousLinearMap.snd ℝ Y ℂ
  let i := ContinuousLinearMap.inr ℝ Y ℂ
  have he : P.D - Q.D = i ∘L p ∘L (P.D - Q.D) := by
    ext v
    · exact sub_eq_zero.mpr (hd v)
    · rfl
  constructor
  · rw [hl, sub_self]
    exact isCompactOperator_zero
  · rw [he]
    exact (h.comp_clm (p ∘L (P.D - Q.D))).clm_comp i

/-- Multiplication of the last row by a nonzero complex number gives the
same cross sign, comparing orientations via the link. -/
theorem cross_rotate (P Q : OperatorPair Z X (Y × ℂ))
    (hp : P.Free) (hi : P.index = 0) (hs : Function.Surjective P.D)
    (u : ℂˣ) (hl : Q.L = P.L)
    (hd : ∀ v, Q.D v = rotated (.refl ℝ Y) u (P.D v)) (o : Q.Orientation) :
    Function.Surjective Q.D ∧
      P.crossSign (Q.segmentTransport P o) = Q.crossSign o := by
  let e := rotated (.refl ℝ Y)
  let R (z : ℂˣ) : OperatorPair Z X (Y × ℂ) :=
    ⟨P.L, (e z).toContinuousLinearMap ∘L P.D⟩
  have h1 : R 1 = P := by
    refine OperatorPair.ext rfl ?_
    ext v
    · rfl
    · exact one_mul _
  have hu : R u = Q := by
    refine OperatorPair.ext hl.symm ?_
    exact ContinuousLinearMap.ext fun v => (hd v).symm
  have near (z) : P.AgreeModuloCompact (R z) := near_row _ _ rfl (fun _ => rfl)
  have free (z) : (R z).Free := by
    refine ⟨(near z).isFredholm_iff.mp hp.fredholm, fun v => ?_, hp.gauge_injective⟩
    change e z (P.D (P.L v)) = 0
    rw [hp.is_complex, map_zero]
  have idx (z) : (R z).index = 0 := by rw [← (near z).index_eq hp.fredholm, hi]
  have surj (z) : Function.Surjective (R z).D := (e z).surjective.comp hs
  have hq : Q.IsFredholm := hu ▸ (free u).fredholm
  have seg (z) : ∀ r : unitInterval, (Q.segment (R z) r).IsFredholm := by
    have hn : Q.AgreeModuloCompact (R z) := hu ▸ (near u).symm.trans (near z)
    exact fun r => hn.isFredholm_segment hq _

  -- Vary the last row continuously. The sign is constant as z moves.
  have lc : IsLocallyConstant (fun z => (R z).crossSign (Q.segmentTransport (R z) o)) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro z
    have hr : ContinuousAt R z := by
      rw [ContinuousAt, OperatorPair.tendsto_iff]
      exact ⟨tendsto_const_nhds,
        ((continuous_rotated _).clm_comp continuous_const).continuousAt⟩
    exact ((pairOrientationLimit_const hq (𝓝 z) o).segmentTransport hr (seg z) (.of_forall seg)).crossSign
      (free z) (idx z) (surj z)
  have he := lc.apply_eq_of_preconnectedSpace 1 u
  rw [h1, hu, OperatorPair.segmentTransport_self] at he
  exact ⟨hu ▸ surj u, he⟩

end Linear

/-- Match orientations for two rows, preserving local signs where the rows
differ infinitesimally by multiplication by a nonzero complex number. -/
theorem match_row (hf : FredholmEquation a b f 2) (hs : Line a σ s) (ht : Line a τ t)
    {ot : OrientationField a (row f t)} (hot : ContinuousOrientation a (row f t) ot) :
    ∃ os : OrientationField a (row f s), ContinuousOrientation a (row f s) os ∧
      ∀ x, row f s x = 0 → a.Free x →
        (∃ z : ℂ, z ≠ 0 ∧ ∀ v, fderiv ℝ t x v = z * fderiv ℝ s x v) →
        Function.Surjective (fderiv ℝ (row f s) x) →
          Function.Surjective (fderiv ℝ (row f t) x) ∧
            weight a (row f s) os x = weight a (row f t) ot x := by
  have hg := hs.glob hf
  have hg' := ht.glob hf
  let P := linearization a (row f s)
  let Q := linearization a (row f t)
  refine ⟨fun x => (Q x).segmentTransport (P x) (ot x), fun x => ?_, ?_⟩
  · have hn (x) : (Q x).AgreeModuloCompact (P x) := by
      refine near_row _ _ rfl (fun v => ?_)
      dsimp only [P, Q]
      rw [row_D hf.sm ht.sm, row_D hf.sm hs.sm]
    have seg (x) (r : unitInterval) : ((Q x).segment (P x) r).IsFredholm :=
      (hn x).isFredholm_segment (hg'.fredholm x) _
    obtain ⟨_, hc⟩ := hg.exists_orient
    exact (hot x).segmentTransport (hc x).tends (seg x) (.of_forall seg)
  · rintro x hx hfree ⟨z, hn, hz⟩ hsurj
    have hpf := hg.equiv.free hg.aGood (hg.fredholm x) hx hfree
    let u : ℂˣ := Units.mk0 z hn
    have hd (v) : (Q x).D v = rotated (.refl ℝ Y) u ((P x).D v) := by
      dsimp only [P, Q]
      rw [row_D hf.sm ht.sm, row_D hf.sm hs.sm, hz]
      rfl
    obtain ⟨hsurj', he⟩ :=
      cross_rotate (P x) (Q x) hpf (hg.index x) hsurj u rfl hd (ot x)
    exact ⟨hsurj', congrArg Units.val he⟩

end

/-!
## Divisor law in the transverse case

If (f,s) and (f,t) have transverse, disjoint zeros, then so does (f,s * t)
and the signed counts add.
-/

section

attribute [local simp] row_zero

variable {σ τ : G →G Circle} {s t : X → ℂ} {K : Set X}

omit [LieGroup G] [CompleteSpace X] in
theorem out_mem (hk : a.Stable K) {z : a.OrbitSpace} (hz : z ∈ a.orbitProjection '' K) :
    Quotient.out z ∈ K := by
  obtain ⟨x, hx, hx'⟩ := hz
  have h : a.orbitProjection x = a.orbitProjection (Quotient.out z) :=
    hx'.trans (Quotient.out_eq z).symm
  obtain ⟨g, hg⟩ := a.q_eq_q.mp h
  rw [← hg]
  exact hk g hx

omit [LieGroup G] [CompleteSpace X] [NormedSpace ℝ Y] [CompleteSpace Y] in
theorem isolatedLocus_branch
    (hk : IsolatedLocus a (row f s) K)
    (ht : Continuous t) (hne : ∀ x ∈ K, t x ≠ 0) :
    IsolatedLocus a (row f (s * t)) K where
  stable := hk.stable
  free := hk.free
  compact := hk.compact
  zero := by
    intro x hx
    obtain ⟨h1, h2⟩ := (row_zero ..).mp (hk.zero x hx)
    simp [h1, h2]
  isolated := by
    intro x hx
    filter_upwards [hk.isolated x hx, ht.continuousAt.eventually_ne (hne x hx)] with y hy hy'
    simpa [hy'] using hy

/-- On a regular island of (f,s) away from the vanishing of t,
(f,s * t) has the same local count. -/
theorem branch_degree {ρ : G →G Circle} {u : X → ℂ}
    (hf : FredholmEquation a b f 2) (hs : Line a σ s) (ht : ContDiff ℝ ∞ t)
    (hu : Line a ρ u) (hu' : u = s * t)
    (hk : IsolatedLocus a (row f s) K)
    (hne : ∀ x ∈ K, t x ≠ 0)
    (hr : RegularZero (row f s) K)
    (hor : Orientable a (rowRep b ρ) (row f u))
    {o : OrientationField a (row f u)} (ho : ContinuousOrientation a (row f u) o) :
    OrientedEquation a (rowRep b ρ) (row f u) K o ∧
      absDegree? a (rowRep b σ) (row f s) K =
        some (degree a (rowRep b ρ) (row f u) K o).natAbs := by
  have hg := hs.glob hf
  have hors := (orientable_iff hf hs hu).mpr hor
  obtain ⟨os, hos, hmatch⟩ := match_row hf hs hu ho
  have hd (x) (hx : x ∈ K) (v) : fderiv ℝ u x v = t x * fderiv ℝ s x v := by
    have hx' := ((row_zero ..).mp (hk.zero x hx)).2
    rw [hu', fderiv_mul (hs.sm.differentiable (by simp) x) (ht.differentiable (by simp) x)]
    simp [hx']
  have hm (x) (hx : x ∈ K) :=
    hmatch x (hk.zero x hx) (hk.free x hx) ⟨_, hne x hx, hd x hx⟩ (hr x hx)

  have hv := (hu.glob hf).valid hor ho (show IsolatedLocus a (row f u) K by
    rw [hu']
    exact isolatedLocus_branch hk ht.continuous hne)
  have hcount : signedCount a (row f s) K os = signedCount a (row f u) K o :=
    finsum_mem_congr rfl (fun _ hz => (hm _ (out_mem hk.stable hz)).2)
  refine ⟨hv, ?_⟩
  rw [absDegree?, ite_eq_left ⟨hg, hors⟩, hg.absoluteDegree_eq hors hk hos,
    (hg.valid hors hos hk).degree_eq hr, hcount, hv.degree_eq (fun x hx => (hm x hx).1)]

theorem degreeTriangle_add (m n : ℤ) :
    DegreeTriangle (some (m + n).natAbs) (some m.natAbs) (some n.natAbs) := by
  exact .inr ⟨_, _, _, rfl, rfl, rfl, by omega⟩

theorem regular_degreeTriangle {Ks Kt : Set X}
    (hf : FredholmEquation a b f 2) (hs : Line a σ s) (ht : Line a τ t)
    (hk : IsolatedLocus a (row f (s * t)) K)
    (hks : IsolatedLocus a (row f s) Ks) (hkt : IsolatedLocus a (row f t) Kt)
    (hrs : RegularZero (row f s) Ks) (hrt : RegularZero (row f t) Kt)
    (hes : Ks = zeros (row f s) K) (het : Kt = zeros (row f t) K)
    (hd : Disjoint Ks Kt) :
    DegreeTriangle
      (absDegree? a (rowRep b (σ * τ)) (row f (s * t)) K)
      (absDegree? a (rowRep b σ) (row f s) Ks)
      (absDegree? a (rowRep b τ) (row f t) Kt) := by
  have hu := hs.mul ht
  by_cases hor : Orientable a (rowRep b (σ * τ)) (row f (s * t))
  · have hmem (x) : x ∈ Ks ↔ x ∈ K ∧ s x = 0 := by
      by_cases hx : x ∈ K
      · simp [hes, zeros, hx, ((row_zero ..).mp (hk.zero x hx)).1]
      · simp [hes, zeros, hx]
    have hmem' (x) : x ∈ Kt ↔ x ∈ K ∧ t x = 0 := by
      by_cases hx : x ∈ K
      · simp [het, zeros, hx, ((row_zero ..).mp (hk.zero x hx)).1]
      · simp [het, zeros, hx]
    have he : K = Ks ∪ Kt := by
      ext x
      rw [mem_union, hmem, hmem', ← and_or_left, Iff.comm, and_iff_left_iff_imp]
      exact fun hx => mul_eq_zero.mp ((row_zero ..).mp (hk.zero x hx)).2
    have hne (x) (hx : x ∈ Ks) : t x ≠ 0 :=
      fun he => disjoint_left.mp hd hx ((hmem' x).mpr ⟨((hmem x).mp hx).1, he⟩)
    have hne' (x) (hx : x ∈ Kt) : s x ≠ 0 :=
      fun he => disjoint_left.mp hd.symm hx ((hmem x).mpr ⟨((hmem' x).mp hx).1, he⟩)

    have hg := hu.glob hf
    obtain ⟨o, ho⟩ := hg.exists_orient
    obtain ⟨hvs, hds⟩ := branch_degree hf hs ht.sm hu rfl hks hne hrs hor ho
    obtain ⟨hvt, hdt⟩ := branch_degree hf ht hs.sm hu (mul_comm ..) hkt hne' hrt hor ho
    rw [hds, hdt, absDegree?, ite_eq_left ⟨hg, hor⟩, hg.absoluteDegree_eq hor hk ho,
      he, hvs.degree_union hvt hd]
    exact degreeTriangle_add ..
  · have h1 := (orientable_iff hf hs hu).not.mpr hor
    have h2 := (orientable_iff hf ht hu).not.mpr hor
    simp [DegreeTriangle, absDegree?, hor, h1, h2]

end

/-! ## Reduction to the transverse case -/

attribute [local simp] row_zero

section Families

variable {P : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- A smooth family of equations. -/
structure Sweep (a : AffineAction G X) (b : SmoothRepresentation G Y) (F : P → X → Y) (i : ℤ) :
    Prop where
  glob (p : P) : FredholmEquation a b (F p) i
  sm : ContDiff ℝ ∞ (uncurry F)

abbrev localFilter (p : P) : Filter P := 𝓝 p ⊓ residual P

namespace Sweep

variable {F : P → X → Y} {p : P} {K : P → Set X}

omit [CompleteSpace X] [CompleteSpace Y] [FiniteDimensional ℝ P] in
theorem familyC (h : Sweep a b F i) (q : P) (x : X) :
    SmoothFamilyAt F q x :=
  .of_contDiffAt h.sm.contDiffAt

omit [FiniteDimensional ℝ P] in
theorem deform (h : Sweep a b F i)
    {k : Set X} (hk : IsolatedLocus a (F p) k) :
    ∃ K : P → Set X, K p = k ∧ ∀ᶠ q in 𝓝 p, IsolatedFamilyAt a F K q :=
  hk.deform (h.glob p).aGood (fun x _ => (h.glob p).fredholm x)
    (.of_forall fun q => (h.glob q).equiv)
    (fun _ _ => .of_forall fun _ => h.familyC ..)

omit [FiniteDimensional ℝ P] in
theorem persists (h : Sweep a b F i)
    (hk : ∀ᶠ q in 𝓝 p, IsolatedFamilyAt a F K q) :
    ∀ᶠ q in localFilter p,
      IsolatedLocus a (F q) (K q) ∧
        absDegree? a b (F p) (K p) = absDegree? a b (F q) (K q) := by
  obtain ⟨r, hr, hs⟩ := Metric.eventually_nhds_iff.mp hk
  have : PreconnectedSpace (Metric.ball p r) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_ball p r).isPreconnected
  have hK (q : Metric.ball p r) := hs q.property
  apply Filter.Eventually.filter_mono inf_le_left
  filter_upwards [hk, Metric.ball_mem_nhds p hr] with q hq hqr
  refine ⟨hq.toIsolatedLocus, ?_⟩
  exact absDegree?_family (f := fun q : Metric.ball p r => F q) (K := fun q => K q)
    (fun q => ⟨_, h.glob q⟩)
    (fun q x => (h.familyC q x).comp_param continuous_subtype_val.continuousAt)
    (fun q => (hK q).comp continuous_subtype_val.continuousAt)
    ⟨p, Metric.mem_ball_self hr⟩ ⟨q, hqr⟩

theorem regular (h : Sweep a b F i)
    (hk : ∀ᶠ q in 𝓝 p, IsolatedFamilyAt a F K q)
    (hs : ∀ x ∈ K p, Surjective (fderiv ℝ (uncurry F) (p, x))) :
    ∀ᶠ q in localFilter p, RegularZero (F q) (K q) :=
  Transversality.transverse (h.glob p).aGood hk.self_of_nhds.upper
    (hk.mono fun _ hq => hq.zero) hk.self_of_nhds.free
    (.of_forall fun q => (h.glob q).equiv)
    (fun _ _ => .of_forall fun _ => h.sm.contDiffAt)
    (fun x _ => (h.glob p).fredholm x) hs

/-- Apply Sard and degree invariance to an equation whose zeros cut out a
sub-island of the master island family `K`. -/
theorem branch {Z : Type}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {M : P → X → Z}
    (h : Sweep a b F i)
    (hk : ∀ᶠ q in 𝓝 p, IsolatedFamilyAt a M K q)
    (hzero : ∀ q x, F q x = 0 → M q x = 0)
    (hs : ∀ x ∈ K p, Surjective (fderiv ℝ (uncurry F) (p, x))) :
    ∀ᶠ q in localFilter p,
      RegularZero (F q) (zeros (F q) (K q)) ∧
      IsolatedLocus a (F q) (zeros (F q) (K q)) ∧
      absDegree? a b (F p) (zeros (F p) (K p)) =
        absDegree? a b (F q) (zeros (F q) (K q)) := by
  have hk' : ∀ᶠ q in 𝓝 p, IsolatedFamilyAt a F (fun q => zeros (F q) (K q)) q :=
    hk.mono fun _ hq => hq.zeros (fun q => (h.glob q).equiv) h.sm.continuous hzero
  exact (h.regular hk' fun x hx => hs x hx.1).and (h.persists hk')

end Sweep

theorem no_solutions (hf : FredholmEquation a b f i) (hi : i < 0)
    {K : Set X} (hk : IsolatedLocus a f K) (hr : RegularZero f K)
    {x} (hx : x ∈ K) : False := by
  have hg := hf.fredholm x
  have hfree := hf.equiv.free hf.aGood hg (hk.zero x hx) (hk.free x hx)
  have hleft := hfree.lift
  have hs := (hfree.surjective_augment_iff hleft).mpr (hr x hx)
  have hn := ContinuousLinearMap.index_nonneg_of_surjective hs
  rw [hg.index_augment hleft.adm, hf.index] at hn
  exact (not_le_of_gt hi) hn

end Families

variable {σ τ : G →G Circle} {s t : X → ℂ} {k : Set X}

/-- The divisor law, with `k` the island of (f,s * t). -/
def Law (a : AffineAction G X) (b : SmoothRepresentation G Y) (σ τ : G →G Circle)
    (f : X → Y) (s t : X → ℂ) (k : Set X) : Prop :=
  DegreeTriangle
    (absDegree? a (rowRep b (σ * τ)) (row f (s * t)) k)
    (absDegree? a (rowRep b σ) (row f s) (zeros (row f s) k))
    (absDegree? a (rowRep b τ) (row f t) (zeros (row f t) k))

section Perturb

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {F : P → X → Y} {S T : P → X → ℂ}

theorem law_submersive
    (hf : ∀ p, FredholmEquation a b (F p) 2)
    (hs : ∀ p, Line a σ (S p)) (ht : ∀ p, Line a τ (T p))
    (hsm : ContDiff ℝ ∞ (uncurry (fun p => row (row (F p) (S p)) (T p))))
    (hk : IsolatedLocus a (row (F 0) (S 0 * T 0)) k)
    (hsub : ∀ x ∈ k,
      Surjective (fderiv ℝ (uncurry (fun p => row (row (F p) (S p)) (T p))) (0, x))) :
    Law a b σ τ (F 0) (S 0) (T 0) k := by
  let A p := row (F p) (S p)
  let B p := row (F p) (T p)
  let C p := row (F p) (S p * T p)
  let J p := row (row (F p) (S p)) (T p)
  change ContDiff ℝ ∞ (uncurry J) at hsm
  have hA : Sweep a (rowRep b σ) A 0 :=
    ⟨fun p => (hs p).glob (hf p), hsm.fst⟩
  have hB : Sweep a (rowRep b τ) B 0 :=
    ⟨fun p => (ht p).glob (hf p), hsm.fst.fst.prodMk hsm.snd⟩
  have hC : Sweep a (rowRep b (σ * τ)) C 0 :=
    ⟨fun p => ((hs p).mul (ht p)).glob (hf p), hsm.fst.fst.prodMk (hsm.fst.snd.mul hsm.snd)⟩
  have hJ : Sweep a (rowRep (rowRep b σ) τ) J (-2) :=
    ⟨fun p => (ht p).shift (hA.glob p), hsm⟩
  have zac (p x) : A p x = 0 → C p x = 0 := by
    simp only [A, C, row_zero, Pi.mul_apply]
    rintro ⟨h, h'⟩
    rw [h, h', zero_mul]; exact ⟨rfl, rfl⟩
  have zbc (p x) : B p x = 0 → C p x = 0 := by
    simp only [B, C, row_zero, Pi.mul_apply]
    rintro ⟨h, h'⟩
    rw [h, h', mul_zero]; exact ⟨rfl, rfl⟩
  have zjc (p x) (h : J p x = 0) : C p x = 0 :=
    zac _ _ (congrArg Prod.fst h)

  -- Continue the island of C and cut out the branch sub-islands.
  obtain ⟨K, rfl, hK⟩ := hC.deform hk
  have hd (x) := (hsm.differentiable (by simp) (0, x)).hasFDerivAt
  have hsa (x) (hx : x ∈ K 0) : Surjective (fderiv ℝ (uncurry A) (0, x)) := by
    have he : fderiv ℝ (uncurry A) (0, x) = _ := (hd x).fst.fderiv
    rw [he]
    intro y
    obtain ⟨v, hv⟩ := hsub x hx (y, 0)
    exact ⟨v, congrArg Prod.fst hv⟩
  have hsb (x) (hx : x ∈ K 0) : Surjective (fderiv ℝ (uncurry B) (0, x)) := by
    have he : fderiv ℝ (uncurry B) (0, x) = _ :=
      ((hd x).fst.fst.prodMk (hd x).snd).fderiv
    rw [he]
    intro y
    obtain ⟨v, hv⟩ := hsub x hx ((y.1, 0),y.2)
    exact ⟨v, congrArg (fun z => (z.1.1, z.2)) hv⟩

  -- Choose one parameter generic for A, B, and J.
  have ev := (hC.persists hK).and <| (hA.branch hK zac hsa).and <|
    (hB.branch hK zbc hsb).and (hJ.branch hK zjc hsub)
  have : (localFilter (0 : P)).NeBot := Transversality.residual_neBot _
  obtain ⟨p, ⟨ic, dc⟩, ⟨ra, ia, da⟩, ⟨rb, ib, db⟩, rj, ij, -⟩ := ev.exists

  -- At that parameter, the two divisors are disjoint, since J has negative index.
  have disj : Disjoint (zeros (A p) (K p)) (zeros (B p) (K p)) := by
    rw [disjoint_left]
    rintro x ⟨hx, ha : A p x = 0⟩ ⟨-, hb : B p x = 0⟩
    have hb' := congrArg Prod.snd hb
    have hj : J p x = 0 := Prod.ext ha hb'
    exact no_solutions (hJ.glob p) (by decide) ij rj (x := x) ⟨hx, hj⟩

  unfold Law
  rw [dc, da, db]
  exact regular_degreeTriangle (hf p) (hs p) (ht p) ic ia ib ra rb rfl rfl disj

end Perturb

theorem exists_joint (hf : FredholmEquation a b f i)
    (hc : IsCompact (a.orbitProjection '' k)) (hfree : ∀ x ∈ k, a.Free x) :
    ∃ (n : ℕ) (F : (Fin n → ℝ) → X → Y), F 0 = f ∧
      (∀ p, FredholmEquation a b (F p) i) ∧ ContDiff ℝ ∞ (uncurry F) ∧
      (∀ x ∈ k, Surjective (fderiv ℝ (uncurry F) (0, x))) := by
  obtain ⟨n, ν, h, hs⟩ := Transversality.exists_spanning hf.aGood hf.bGood hc hfree
    (fun _ _ => hf.sm.contDiffAt) hf.equiv (fun _ _ => hf.fredholm _)
  refine ⟨n, fun p x => f x + ν x p, by simp, fun p => ?_,
    (hf.sm.comp contDiff_snd).add ((h.sm.comp contDiff_snd).clm_apply contDiff_fst),
    fun x hx => (hs x hx).surjective hf.sm.contDiffAt h.sm⟩
  have hsm := h.sm.clm_apply (contDiff_const (c := p))
  apply hf.perturb _ (hf.sm.add hsm)
  · intro x
    rw [fderiv_fun_add (hf.sm.differentiable (by simp) x) (hsm.differentiable (by simp) x),
      add_sub_cancel_left]
    exact h.compact p x
  · intro g x
    exact (congrArg₂ (· + ·) (hf.equiv g x) (h.equiv p g x)).trans (map_add _ _ _).symm

theorem unrow {s : X → ℂ} (h : FredholmEquation a (rowRep b σ) (row f s) i) :
    FredholmEquation a b f (i + 2) ∧ Line a σ s := by
  have h' := h.del_row
  rw [Complex.finrank_real_complex] at h'
  exact ⟨h', fun g x => congrArg Prod.snd (h.equiv g x), h.sm.snd⟩

theorem law_two (hf : FredholmEquation a b f 2) (hs : Line a σ s) (ht : Line a τ t)
    (hk : IsolatedLocus a (row f (s * t)) k) : Law a b σ τ f s t k := by
  -- Find a perturbation for the joint problem J = (f,s,t), submersive
  -- along the whole island k (including points where J ≠ 0).
  obtain ⟨n, J, hj0, hj, hsm, hsub⟩ :=
    exists_joint (ht.shift (hs.glob hf)) hk.compact hk.free
  let F p x := (J p x).1.1
  let S p x := (J p x).1.2
  let T p x := (J p x).2
  change ∀ p, FredholmEquation a _ (row (row (F p) (S p)) (T p)) _ at hj
  have ht' (p) := unrow (hj p)
  have hs' (p) := unrow (ht' p).1
  have hf0 : F 0 = f := by funext x; dsimp only [F]; rw [hj0]; rfl
  have hs0 : S 0 = s := by funext x; dsimp only [S]; rw [hj0]; rfl
  have ht0 : T 0 = t := by funext x; dsimp only [T]; rw [hj0]; rfl
  rw [← hf0, ← hs0, ← ht0] at hk ⊢
  exact law_submersive (fun p => (hs' p).1) (fun p => (hs' p).2)
    (fun p => (ht' p).2) hsm hk hsub

omit [CompleteSpace X] in
theorem none_of_index (hf : FredholmEquation a b f i) (hi : i ≠ 0) (k : Set X) :
    absDegree? a b f k = none := by
  have h : ¬ FredholmEquation a b f 0 := fun h => hi ((hf.index 0).symm.trans (h.index 0))
  simp [absDegree?, h]

theorem law (hf : FredholmEquation a b f i) (hs : Line a σ s) (ht : Line a τ t)
    (hk : IsolatedLocus a (row f (s * t)) k) : Law a b σ τ f s t k := by
  by_cases hi : i = 2
  · subst i
    exact law_two hf hs ht hk
  · have hi' : i - 2 ≠ 0 := sub_ne_zero.mpr hi
    exact .inl ⟨none_of_index ((hs.mul ht).shift hf) hi' _,
      none_of_index (hs.shift hf) hi' _,
      none_of_index (ht.shift hf) hi' _⟩

public theorem degree_of_product
    {A : Set X}
    (hf : FredholmEquation a b f i)
    (es : Equivariant a (characterRepresentation σ) s) (hs : ContDiff ℝ ∞ s)
    (et : Equivariant a (characterRepresentation τ) t) (ht : ContDiff ℝ ∞ t)
    (h : IsolatedLocus a (fun x => (f x, s x * t x)) (zeros (fun x => (f x, s x * t x)) A)) :
    DegreeTriangle
      (absDegree? a (b.prod (characterRepresentation (σ * τ)))
        (fun x => (f x, s x * t x)) (zeros (fun x => (f x, s x * t x)) A))
      (absDegree? a (b.prod (characterRepresentation σ))
        (fun x => (f x, s x)) (zeros (fun x => (f x, s x)) A))
      (absDegree? a (b.prod (characterRepresentation τ))
        (fun x => (f x, t x)) (zeros (fun x => (f x, t x)) A)) := by
  let K := zeros (row f (s * t)) A
  have hl := law hf (show Line _ _ _ from ⟨es, hs⟩) ⟨et, ht⟩ (k := K) h
  have hs' : zeros (row f s) K = zeros (row f s) A := by
    ext x
    simp [K, zeros]
    tauto
  have ht' : zeros (row f t) K = zeros (row f t) A := by
    ext x
    simp [K, zeros]
    tauto
  rw [Law, hs', ht'] at hl
  exact hl

end Yamabe.TorusCap.Divisor

end

end OAI
