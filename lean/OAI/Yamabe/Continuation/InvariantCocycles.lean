module

public import OAI.Yamabe.Cohomology.CohomologyAlgebra
import Mathlib.Algebra.Module.Rat
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Zorn
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Abel
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Metrizable.Uniformity

namespace OAI

/-!
# Making a cocycle simultaneously invariant

Algebraic ingredient in surjectivity of cohomology pullback for abelian deck
covers where translations admit equivariant chain homotopies to the identity.
See `exists_invariant` and, for the application to Alexander–Spanier cochains, `invariant`.

Here is the idea. For an abelian deck group D, write M for the rational Alexander–Spanier
cochains upstairs. Think of M as an injective module: we use only that
systems of pure difference equations (g-1)b = z_g solvable after embedding
into the coinduced module are solvable already in M. This is given by a
diagonal evaluation trick using the sheet labels of the first points of Alexander–Spanier
tuples.

For a cocycle c, `step` makes c invariant under one more g, modifying it by
the coboundary of a cochain invariant under everything that already fixed c.
Indeed, equivariant homotopy gives a cochain z (also invariant under all
those h fixing c) with d z = (g-1)c. In the case c has infinite orbit under
g, we integrate z by solving (g-1)w = z, (h-1)w = 0. These can be solved in
the coinduced module by ordinary recursion along g-orbits on D/Stab(c)
(we use chosen integer-valued heights on these free orbits), so can be
solved in M. In the finite orbit case we use rational averaging instead.

How to iterate such a step through possibly infinitely many elements?
We want (g-1)b satisfying d ((g-1)b) = (g-1)c simultaneously. The strong
compatibility of `step` is precisely what ensures values of (g-1)b need
not be disturbed once attained. Then at limit stages, realizing the stable
values of the differences by a single b again reduces to doing it in the
coinduced module; there we take pointwise "limits" (`limitDifferences`).
`allDifferences` organizes this using Zorn's lemma.
-/

namespace Yamabe.Continuation.RationalCohomology.Deck

open Function Finset Filter

variable (D M : Type*) [CommGroup D] [AddCommGroup M] [DistribMulAction D M]

/-- Consequence of being a summand of a coinduced module. For a system of
equations `g b - b = z`, if there is a solution in `D → M` for the
right-hand sides `x ↦ x z`, then there is a solution in `M` itself. -/
def IntegratesDiff : Prop :=
  ∀ f : D → M, ∃ b : M, ∀ (g : D) (z : M), (∀ x, f (x * g) - f x = x • z) → g • b - b = z

variable {D M}

/-- An arbitrary "limit" preserving differences that eventually stabilize. -/
theorem limitDifferences {ι : Type*} (l : Filter ι) [l.NeBot] :
    ∃ L : (ι → M) → M, ∀ a b z, (∀ᶠ i in l, a i - b i = z) → L a - L b = z := by
  let s : Setoid (ι → M) := {
    r a b := ∃ z, ∀ᶠ i in l, a i - b i = z
    iseqv := {
      refl a := ⟨0, Eventually.of_forall fun i => sub_self _⟩
      symm := by
        rintro a b ⟨z, h⟩
        exact ⟨-z, h.mono fun i hi => by rw [← hi, neg_sub]⟩
      trans := by
        rintro a b c ⟨z, h⟩ ⟨w, k⟩
        exact ⟨z+w, (h.and k).mono fun i hi => by rw [← hi.1, ← hi.2, sub_add_sub_cancel]⟩
    }
  }
  have aux (a : ι → M) : ∃ z, ∀ᶠ i in l, a i - (Quotient.mk s a).out i = z :=
    Quotient.exact (Quotient.out_eq (Quotient.mk s a)).symm
  choose L hL using aux
  refine ⟨L, fun a b z h => ?_⟩
  have e : Quotient.mk s a = Quotient.mk s b := Quotient.sound ⟨z, h⟩
  obtain ⟨i, ha, hb, he⟩ := ((hL a).and ((hL b).and h)).exists
  rwa [← ha, ← hb, e, sub_sub_sub_cancel_right]

theorem periodic {c : M} {g : D} (h : ¬Injective (fun k : ℤ => g ^ k • c)) :
    ∃ n : ℕ, n ≠ 0 ∧ g ^ n • c = c := by
  obtain ⟨k, l, he, hne⟩ := not_injective_iff.mp h
  have aux (a b : ℤ) (hlt : a < b) (he : g ^ a • c = g ^ b • c) :
      ∃ n : ℕ, n ≠ 0 ∧ g ^ n • c = c := by
    refine ⟨(b - a).toNat, by omega, ?_⟩
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_sub, mul_comm, mul_smul, ← he,
      inv_smul_smul]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact aux k l hlt he
  · exact aux l k hgt he.symm

/-- In the nonperiodic case, choose origins in the ℤ-orbits. -/
theorem heights {c : M} {g : D} (h : Injective (fun k : ℤ => g ^ k • c)) :
    ∃ L : M → ℤ, ∀ x : D, L ((x * g) • c) = L (x • c) + 1 := by
  let s : Setoid M := {
    r a b := ∃ k : ℤ, a = g ^ k • b
    iseqv := {
      refl a := ⟨0, by rw [zpow_zero, one_smul]⟩
      symm := by
        rintro a b ⟨k, rfl⟩
        exact ⟨-k, by rw [zpow_neg, inv_smul_smul]⟩
      trans := by
        rintro a b c ⟨k, rfl⟩ ⟨l, rfl⟩
        exact ⟨k+l, by rw [zpow_add, mul_smul]⟩
    }
  }
  -- Choose k with basepoint = g^k • a; height = -k
  have aux (a : M) : ∃ k : ℤ, (Quotient.mk s a).out = g ^ k • a :=
    Quotient.exact (Quotient.out_eq (Quotient.mk s a))
  choose f hf using aux
  refine ⟨fun a => -f a, fun x => ?_⟩
  have e : Quotient.mk s ((x * g) • c) = Quotient.mk s (x • c) :=
    Quotient.sound ⟨1, by rw [zpow_one, mul_comm, mul_smul]⟩
  have H := congrArg Quotient.out e
  rw [hf, hf] at H
  have : f ((x*g) • c) + 1 = f (x • c) := by
    apply h
    apply MulAction.injective x
    simpa only [zpow_add, zpow_one, mul_smul, smul_comm (g ^ (_ : ℤ)) x] using H
  dsimp only
  omega

/-- Bi-infinite recursion. -/
theorem recursion (g : D) (z : M) :
    ∃ p : ℤ → M, (∀ k, g • p (k+1) = p k + z) ∧ ∀ h : D, h • z = z → ∀ k, h • p k = p k := by
  let t : Equiv.Perm M := {
    toFun a := g⁻¹ • (a + z)
    invFun b := g • b - z
    left_inv a := by dsimp only; rw [smul_inv_smul, add_sub_cancel_right]
    right_inv b := by dsimp only; rw [sub_add_cancel, inv_smul_smul]
  }
  let p (k : ℤ) := (t ^ k) 0
  have hp (k : ℤ) : g • p (k+1) = p k + z := by
    dsimp only [p]
    rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
    exact smul_inv_smul g _
  refine ⟨p, hp, fun h hh k => ?_⟩
  induction k using Int.inductionOn' (b := 0) with
  | zero => simp [p]
  | succ k _ ih =>
    apply MulAction.injective g
    dsimp only
    rw [smul_comm g h, hp, smul_add, ih, hh]
  | pred k _ ih =>
    have e := hp (k-1)
    rw [sub_add_cancel] at e
    rw [eq_sub_iff_add_eq.mpr e.symm, smul_sub, smul_comm h g, ih, hh]

theorem integrateSingle {c z : M} {g : D} (hd : IntegratesDiff D M)
    (hinf : Injective (fun k : ℤ => g ^ k • c))
    (hz : ∀ h : D, h • c = c → h • z = z) :
    ∃ w : M, g • w - w = z ∧ ∀ h : D, h • c = c → h • w = w := by
  obtain ⟨L, hL⟩ := heights hinf
  obtain ⟨p, hp, hp'⟩ := recursion g z
  obtain ⟨w, hw⟩ := hd (fun x => x • p (L (x • c)))
  refine ⟨w, hw _ _ (fun x => ?_), fun h hh => sub_eq_zero.mp (hw _ _ (fun x => ?_))⟩
  · rw [hL, mul_smul, hp, smul_add, add_sub_cancel_left]
  · rw [mul_smul, mul_smul, hh, hp' h (hz h hh), sub_self, smul_zero]

variable [Module ℚ M]
variable (d : M →ₗ[ℚ] M)

/-- Successor step: arrange invariance of `c` modulo a coboundary `d w` for one
new `g`, choosing `w` itself invariant under all `h` already stabilizing `c`. -/
theorem step (hd : IntegratesDiff D M) (de : ∀ (g : D) a, d (g • a) = g • d a)
    (c : M) (hom : ∀ g : D, ∃ z : M, d z = g • c - c ∧ ∀ h : D, h • c = c → h • z = z)
    (g : D) :
    ∃ w : M, g • (c - d w) = c - d w ∧ ∀ h : D, h • c = c → h • w = w := by
  by_cases hinf : Injective (fun k : ℤ => g ^ k • c)
  · -- Infinite orbit: integrate the chain homotopy primitive along that orbit
    obtain ⟨z, hz, hze⟩ := hom g
    obtain ⟨w, hw, hwe⟩ := integrateSingle hd hinf hze
    refine ⟨w, ?_, hwe⟩
    rw [smul_sub, sub_eq_sub_iff_sub_eq_sub, ← hz, ← hw, map_sub, de]
  · -- Finite orbit: average
    obtain ⟨n, hn, hgc⟩ := periodic hinf
    let s := range n
    have hs : #s = n := card_range n
    let a := (n : ℚ)⁻¹
    choose z hz hze using hom
    let w := -(a • ∑ i ∈ s, z (g ^ i))
    have canc : a • (∑ _i ∈ s, c) = c := by
      rw [sum_const, hs, ← Nat.cast_smul_eq_nsmul ℚ]
      exact inv_smul_smul₀ (Nat.cast_ne_zero.mpr hn) _
    have avg : c - d w = a • ∑ i ∈ s, g ^ i • c := by
      simp only [w, map_neg, map_smul, map_sum, hz, sum_sub_distrib, smul_sub, canc]
      abel
    refine ⟨w, ?_, fun h hh => ?_⟩
    · rw [avg, smul_comm, smul_sum]
      refine congrArg (a • ·) (sub_eq_zero.mp ?_)
      have A := sum_range_sub (fun i => g ^ i • c) n
      simpa only [pow_succ', mul_smul, pow_zero, one_smul, hgc, sub_self, sum_sub_distrib] using A
    · simp only [w, smul_neg, smul_comm h a, smul_sum, fun x => hze x h hh]

omit [Module ℚ M] in
/-- Zorn on difference constraints. A partial solution `a` solves the `g`-constraint
whenever `P g (g•a-a)` holds. Seek a solution to all constraints, assuming any
one extra constraint can always be solved by modifying `a` compatibly (preserving
the values of differences where `a` is already a solution). -/
theorem allDifferences (hd : IntegratesDiff D M) (P : D → M → Prop)
    (succ : ∀ (a : M) (g : D), ∃ b : M, P g (g • b - b) ∧
      ∀ h : D, P h (h • a - a) → h • b - b = h • a - a) :
    ∃ a : M, ∀ g : D, P g (g • a - a) := by
  let r (a b : M) := ∀ g : D, P g (g • a - a) → g • b - b = g • a - a
  have : Std.Refl r := ⟨fun _ _ _ => rfl⟩
  have trans {a b c : M} (hab : r a b) (hbc : r b c) : r a c :=
    fun g hg => (hbc g (by rwa [hab g hg])).trans (hab g hg)
  have upper (s : Set M) (hs : IsChain r s) (ne : s.Nonempty) : ∃ ub, ∀ a ∈ s, r a ub := by
    let : Preorder s := {
      le a b := r a.val b.val
      le_refl _ _ _ := rfl
      le_trans _ _ _ := trans
    }
    have : IsDirectedOrder s := by
      constructor
      intro a b
      exact (hs.total a.property b.property).elim (fun h => ⟨b, h, le_rfl⟩) (fun h => ⟨a, le_rfl, h⟩)
    have := ne.coe_sort
    -- Take the limit in coinduced coordinates. This need not preserve any
    -- structure beyond the stabilizing differences!
    obtain ⟨L, hL⟩ := limitDifferences (M := M) (atTop : Filter s)
    obtain ⟨b, hb⟩ := hd (fun x => L (fun a => x • a.val))
    refine ⟨b, fun a ha g hg => hb _ _ fun x => hL _ _ _ ?_⟩
    refine (eventually_ge_atTop (⟨a, ha⟩ : s)).mono (fun t ht => ?_)
    rw [mul_smul, ← smul_sub, ht g hg]
  obtain ⟨a, ha⟩ := exists_maximal_of_nonempty_chains_bounded upper trans
  refine ⟨a, fun g => ?_⟩
  obtain ⟨b, hgb, hb⟩ := succ a g
  rwa [ha b hb g hgb]

/-- An action of an abelian group on a rational cochain complex whose cochains
are a summand of a coinduced module, such that each element acts equivariantly
chain homotopic to the identity, leaves representatives of all cohomology classes
strictly invariant. We use just the weaker difference-solvability hypothesis
`hd` and the consequence `hom` of equivariant chain homotopies. -/
theorem exists_invariant (hd : IntegratesDiff D M)
    (dd : ∀ a, d (d a) = 0) (de : ∀ (g : D) a, d (g • a) = g • d a)
    (hom : ∀ a, d a = 0 → ∀ g : D,
      ∃ z : M, d z = g • a - a ∧ ∀ h : D, h • a = a → h • z = z)
    {c : M} (hc : d c = 0) :
    ∃ b : M, ∀ g : D, g • (c - d b) = c - d b := by
  let P (g : D) (z : M) := g • c - c = d z
  have iff (g : D) (a : M) : g • (c - d a) = c - d a ↔ P g (g • a - a) := by
    dsimp only [P]
    rw [smul_sub, sub_eq_sub_iff_sub_eq_sub, map_sub, de]
  simp_rw [iff]
  refine allDifferences hd P fun a g => ?_
  obtain ⟨w, hw, hwe⟩ := step d hd de (c - d a) (hom _ (by rw [map_sub, hc, dd, sub_self])) g
  refine ⟨a+w, ?_, fun h hh => ?_⟩
  · rwa [← iff, map_add, ← sub_sub]
  · rw [smul_add, hwe h ((iff h a).mpr hh), add_sub_add_right_eq_sub]

end Yamabe.Continuation.RationalCohomology.Deck

/-!
# Labeling sheets
-/

namespace Yamabe.Continuation.RationalCohomology.Deck

open Topology TopologicalSpace Function Filter Set

variable {A G : Type*} [TopologicalSpace A] [Group A] [IsTopologicalGroup A]
    [TopologicalSpace G] [Group G] (f : A →ₜ* G)

omit [IsTopologicalGroup A] in
lemma constant (hf : IsLocalHomeomorph f) {d : A → A} {x : A} (hd : ContinuousAt d x)
    (he : ∀ᶠ y in 𝓝 x, f (d y) = 1) :
    ∀ᶠ y in 𝓝 x, d y = d x := by
  obtain ⟨U, ho, hx, hi⟩ := hf.isLocallyInjective (d x)
  have hu : ∀ᶠ y in 𝓝 x, d y ∈ U := hd (ho.mem_nhds hx)
  exact (hu.and he).mono fun y hy => hi hy.1 hx (hy.2.trans he.self_of_nhds.symm)

/-- The kernel of a locally trivial covering homomorphism is central in a
connected covering group. -/
public theorem central [PreconnectedSpace A] (hf : IsLocalHomeomorph f) (g : f.ker) (x : A) :
    x * g.val = g.val * x := by
  let d := fun y : A => y * g.val * y⁻¹
  have hd : Continuous d := (continuous_id.mul continuous_const).mul continuous_id.inv
  have lc : IsLocallyConstant d := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro y
    refine constant f hf hd.continuousAt (Eventually.of_forall fun z => ?_)
    dsimp only [d]
    rw [map_mul, map_mul, show f g = 1 from g.property, mul_one, map_inv, mul_inv_cancel]
  have h := lc.apply_eq_of_preconnectedSpace x 1
  dsimp only [d] at h
  rw [one_mul, inv_one, mul_one, mul_inv_eq_iff_eq_mul] at h
  exact h

theorem refinement {X : Type*} [TopologicalSpace X] [MetrizableSpace X]
    (U : X → Set X) (hU : ∀ x, U x ∈ 𝓝 x) :
    ∃ V : X → Set X, (∀ x, IsClosed (V x)) ∧ (∀ x, ∃ i, x ∈ V i) ∧ LocallyFinite V ∧
      ∀ x, V x ⊆ U x := by
  let : MetricSpace X := metrizableSpaceMetric X
  choose W nw cw sw using fun x => exists_mem_nhds_isClosed_subset (hU x)
  obtain ⟨v, _, cov, lf, sub⟩ := precise_refinement (fun x => interior (W x))
    (fun _ => isOpen_interior)
    (iUnion_eq_univ_iff.mpr fun x => ⟨x, mem_interior_iff_mem_nhds.mpr (nw x)⟩)
  refine ⟨fun x => closure (v x), fun _ => isClosed_closure, fun x => ?_, lf.closure, fun x => ?_⟩
  · obtain ⟨i, hi⟩ := iUnion_eq_univ_iff.mp cov x
    exact ⟨i, subset_closure hi⟩
  · exact (closure_minimal ((sub x).trans interior_subset) (cw x)).trans (sw x)

/-- Equivariant (not continuous) labels with finite range near each point. -/
public theorem labels [MetrizableSpace G] (hf : IsLocalHomeomorph f) (surj : Surjective f) :
    ∃ L : A → f.ker, (∀ (g : f.ker) x, L (g.val * x) = g * L x) ∧
      ∀ x, ∃ S : Set f.ker, S.Finite ∧ ∀ᶠ y in 𝓝 x, L y ∈ S := by
  have charts (x : G) : ∃ e : OpenPartialHomeomorph A G, x ∈ e.target ∧ ⇑f = e := by
    obtain ⟨x, rfl⟩ := surj x
    obtain ⟨e, hx, eq⟩ := hf x
    exact ⟨e, eq.symm ▸ e.map_source hx, eq⟩
  choose e he eq using charts
  obtain ⟨V, cl, cov, lf, sub⟩ := refinement (fun i => (e i).target)
    (fun i => (e i).open_target.mem_nhds (he i))
  choose j hj using cov
  let d (i : G) (x : A) := x * ((e i).symm (f x))⁻¹
  have hd (i : G) (x : A) (hx : f x ∈ (e i).target) : f (d i x) = 1 := by
    have h : f ((e i).symm (f x)) = f x :=
      (congrFun (eq i) _).trans ((e i).right_inv hx)
    dsimp only [d]
    rw [map_mul, map_inv, h, mul_inv_cancel]
  have lc (x : A) (i : G) (hi : f x ∈ V i) : ∀ᶠ y in 𝓝 x, d i y = d i x := by
    have hx := sub i hi
    apply constant f hf
    · exact continuousAt_id.mul (((e i).symm.continuousAt hx).comp f.continuous.continuousAt).inv
    · have hevent : ∀ᶠ y in 𝓝 x, f y ∈ (e i).target :=
        f.continuous.continuousAt ((e i).open_target.mem_nhds hx)
      exact hevent.mono fun y => hd i y
  refine ⟨fun x => ⟨d (j (f x)) x, hd _ _ (sub _ (hj _))⟩, fun g x => ?_, fun x => ?_⟩
  · apply Subtype.ext
    change d _ _ = g.val * d _ _
    dsimp only [d]
    rw [map_mul, show f g = 1 from g.property, one_mul, mul_assoc]
  · let I := {i | f x ∈ V i}
    have fin : I.Finite := lf.point_finite (f x)
    have indices : ∀ᶠ y in 𝓝 x, j (f y) ∈ I :=
      (f.continuous.continuousAt.tendsto.eventually (lf.eventually_subset cl (f x))).mono
        fun y hy => hy (hj _)
    have values : ∀ᶠ y in 𝓝 x, ∀ i ∈ I, d i y = d i x :=
      (eventually_all_finite fin).mpr (lc x)
    exact ⟨Subtype.val ⁻¹' ((fun i => d i x) '' I),
      (fin.image _).preimage Subtype.val_injective.injOn,
      (indices.and values).mono fun y hy => ⟨_, hy.1, (hy.2 _ hy.1).symm⟩⟩

end Yamabe.Continuation.RationalCohomology.Deck

/-! # Applying invariant representatives to Alexander–Spanier cochains -/

namespace Yamabe.Continuation.RationalCohomology.Deck

open Yamabe.Cohomology.AlexanderSpanier Topology Filter Set

/-- Integrate the differences by diagonal evaluation: use the label of
the first point to select the translated cochain. Local finiteness allows
us to check the required identities simultaneously near each point for
all the labels occurring there, despite potentially infinitely many sheets. -/
theorem integrates {D X : Type*} [CommGroup D] [TopologicalSpace X]
    [DistribMulAction D (cochainComplex X)]
    (t : D → C(X,X)) (act : ∀ g a, g • a = cochainComplex.pull (t g) a)
    (L : X → D) (eq : ∀ g x, L (t g x) = g * L x)
    (fin : ∀ x, ∃ S : Set D, S.Finite ∧ ∀ᶠ y in 𝓝 x, L y ∈ S) :
    IntegratesDiff D (cochainComplex X) := by
  intro f
  let a (k : D) := cochainComplex.representative (k⁻¹ • f k)
  let b : TupleCochain X := ⟨fun x => (a (L x)).run x⟩
  refine ⟨cochainComplex.of b, fun g z h => ?_⟩
  have aux (k : D) :
      cochainComplex.of (TupleCochain.pull (t g) (a (g * k)) - a k) = cochainComplex.of (cochainComplex.representative z) := by
    rw [map_sub, ← cochainComplex.pull_of, ← act]
    simp only [a, cochainComplex.of_rep]
    rw [mul_comm g k, ← mul_smul, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul,
      ← smul_sub, h, inv_smul_smul]
  rw [act, cochainComplex.pull_of, ← map_sub]
  refine Eq.trans ?_ (cochainComplex.of_rep z)
  refine cochainComplex.of_eq.mpr fun x => ?_
  obtain ⟨S, hS, he⟩ := fin x
  choose U n ag using fun k => cochainComplex.of_eq.mp (aux k) x
  have inside : ∀ᶠ y in 𝓝 x, ∀ k ∈ S, y ∈ U k :=
    (eventually_all_finite hS).mpr fun k _ => n k
  refine ⟨{y | L y ∈ S ∧ ∀ k ∈ S, y ∈ U k}, he.and inside, TupleCochain.agrees_iff.mpr ?_⟩
  rintro y ⟨hy, hu⟩ l hl
  have e := TupleCochain.agrees_iff.mp (ag (L y)) y (hu _ hy) l (fun w hw => (hl w hw).2 _ hy)
  simpa only [TupleCochain.sub_run, TupleCochain.pull_run, b, eq] using e

public theorem invariant {D X : Type*} [CommGroup D] [TopologicalSpace X]
    (t : D → C(X,X)) (one : t 1 = .id X)
    (mul : ∀ g h, t (g * h) = (t g).comp (t h))
    (L : X → D) (eq : ∀ g x, L (t g x) = g * L x)
    (fin : ∀ x, ∃ S : Set D, S.Finite ∧ ∀ᶠ y in 𝓝 x, L y ∈ S)
    (hom : ∀ a, (cochainComplex X).d a = 0 → ∀ g,
      ∃ z, (cochainComplex X).d z = cochainComplex.pull (t g) a - a ∧
        ∀ h, cochainComplex.pull (t h) a = a → cochainComplex.pull (t h) z = z)
    {c : cochainComplex X} (hc : (cochainComplex X).d c = 0) :
    ∃ b, ∀ g, cochainComplex.pull (t g) (c - (cochainComplex X).d b) = c - (cochainComplex X).d b := by
  let : DistribMulAction D (cochainComplex X) := {
    smul g a := cochainComplex.pull (t g) a
    one_smul a := by
      change cochainComplex.pull (t 1) a = a
      rw [one, cochainComplex.pull_id]
    mul_smul g h a := by
      change cochainComplex.pull (t (g * h)) a = _
      rw [mul_comm, mul, cochainComplex.pull_comp]
      rfl
    smul_zero g := map_zero (cochainComplex.pull (t g))
    smul_add g := map_add (cochainComplex.pull (t g))
  }
  exact exists_invariant (cochainComplex X).d (integrates t (fun _ _ => rfl) L eq fin)
    (cochainComplex X).d_comp_d (fun g => cochainComplex.d_pull (t g)) hom hc

end Yamabe.Continuation.RationalCohomology.Deck

/-! # A complementary degree-one observation -/

namespace Yamabe.Continuation.RationalCohomology.Deck

open Yamabe.Cohomology.AlexanderSpanier Topology Function

theorem point_constant {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (a : cochainComplex X) (ha : (cochainComplex X).d a = 0) (x y : X) :
    cochainComplex.point a x = cochainComplex.point a y := by
  have h : IsLocallyConstant (cochainComplex.point a) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro z
    rw [← cochainComplex.notMem_supp_d_embed, cochainComplex.embed_point, RationalComplex.d_project, ha, map_zero, supp_zero]
    exact id
  exact h.apply_eq_of_preconnectedSpace _ _

/-- Pullback for an open surjection with connected fibers is injective
on degree-one Alexander–Spanier cohomology: upstairs primitives of pullbacks are constant
on fibers, so descend. Stated for homomorphisms for convenience. -/
public theorem one_injective {E X : Type*} [TopologicalSpace E] [Group E] [IsTopologicalGroup E]
    [TopologicalSpace X] [Group X]
    (q : E →ₜ* X) (hs : Surjective q) (ho : IsOpenMap q) [PreconnectedSpace q.ker]
    {a : H X} (ha : (cochainComplex X).ClassHasDegree 1 a) (hz : H.pull ⟨q, q.continuous⟩ a = 0) : a = 0 := by
  let Q : C(E, X) := ⟨q, q.continuous⟩
  obtain ⟨c, hi, hc, rfl⟩ := ha.rep
  change H.pull Q _ = 0 at hz
  rw [H.pull_cl _ hc, (cochainComplex E).cl_zero (by rw [cochainComplex.d_pull, hc, map_zero])] at hz
  obtain ⟨b, hb⟩ := hz
  have fiber (x y : E) (h : q x = q y) : cochainComplex.point b x = cochainComplex.point b y := by
    let u : C(q.ker, E) := ⟨fun k => x * k, continuous_const.mul continuous_subtype_val⟩
    let v : C(q.ker, E) := .const _ x
    have eq : Q.comp u = Q.comp v := by
      ext k
      change q (x * k) = q x
      rw [map_mul, show q k = 1 from k.property, mul_one]
    have hc' : (cochainComplex q.ker).d (cochainComplex.pull u b - cochainComplex.pull v b) = 0 := by
      rw [map_sub, cochainComplex.d_pull, cochainComplex.d_pull, hb, ← cochainComplex.pull_comp, ← cochainComplex.pull_comp, eq, sub_self]
    let k : q.ker := ⟨x⁻¹ * y, by change q _ = 1; rw [map_mul, map_inv, h, inv_mul_cancel]⟩
    have e := point_constant _ hc' 1 k
    rw [map_sub, cochainComplex.point_pull, cochainComplex.point_pull] at e
    change cochainComplex.point b (x * 1) - cochainComplex.point b x = cochainComplex.point b (x * (x⁻¹ * y)) - cochainComplex.point b x at e
    rw [mul_one, mul_inv_cancel_left] at e
    exact sub_left_inj.mp e
  choose s h using hs
  let g := cochainComplex.point b ∘ s
  have eq : g ∘ Q = cochainComplex.point b := funext fun x => fiber _ _ (h _)
  refine ((cochainComplex X).cl_zero hc).mpr ⟨cochainComplex.embed g, ?_⟩
  have pullEq : cochainComplex.pull Q ((cochainComplex X).d (cochainComplex.embed g)) = cochainComplex.pull Q c := by
    rw [← cochainComplex.d_pull, cochainComplex.pull_embed, eq, cochainComplex.embed_point, RationalComplex.d_project, hb, cochainComplex.p_pull, zero_add, hi.eq]
  apply GermEq.ext
  intro x
  rw [← h x]
  exact (cochainComplex.pull_eq (f := Q) ho).mp pullEq (s x)

end Yamabe.Continuation.RationalCohomology.Deck

end OAI
