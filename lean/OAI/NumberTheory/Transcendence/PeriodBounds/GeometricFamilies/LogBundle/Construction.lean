module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.LogBundle
public import OAI.NumberTheory.Transcendence.PeriodSystems.FilteredComparison.BaseChange
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.EtaleCard
import OAI.NumberTheory.Transcendence.PeriodRelations.LogCharts.Forms
import OAI.NumberTheory.Transcendence.Geo.Along.RBC
import OAI.NumberTheory.Transcendence.Geo.Smooth.PD
import Mathlib.Algebra.BigOperators.Group.Finset.Interval

/-!
# Settling the LogBundleLaws

Perfect, rank count and derived base change for filtered log
de Rham complexes.

Uses and adapts the existing project throughout.
In particular Dry, LogCharts and Geo.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.FilteredBundleTheory

variable {A B : Type} [CommRing A] [CommRing B]

open Module Function
open scoped TensorProduct

/-! ## Splittings -/

section
variable [IsDomain A] {X Y : Cx.{0}} [X.Scalar A] [Y.Scalar A]

lemma slat
    (b : ∃ s : Finset ℤ, ∀ i ∉ s, Subsingleton (X.H i))
    (f : ∀ i, Module.Finite A (X.H i)) (h : ∀ i, Projective A (X.H i)) :
    BoundedCohomology A X where
  bounded := b
  finite := f
  projective := h
  reps i := by
    -- Projectivity lifts the identity map through the quotient onto cohomology, as in the finite place argument.
    obtain ⟨g, e⟩ := Module.projective_lifting_property (X.clLinear A i)
      LinearMap.id (X.clLinear_surjective A i)
    exact ⟨(X.cycleSub A i).subtype.comp g, fun x =>
      ⟨(g x).property, LinearMap.congr_fun e x⟩⟩
  const _ _ _ _ := ReturnBounds.finrank_finite_flat ..

-- Cf. Quality.left
lemma BoundedCohomology.of_retract (s : BoundedCohomology A X)
    (h : ∀ i, ∃ (u : Y.H i →ₗ[A] X.H i) (v : X.H i →ₗ[A] Y.H i), v ∘ₗ u = LinearMap.id) :
    BoundedCohomology A Y := by
  choose u v e using h
  have onto i : Surjective (v i) := fun y => ⟨_, LinearMap.congr_fun (e i) y⟩
  exact slat
    (s.bounded.imp fun _ b i hi => have : Subsingleton (X.H i) := b i hi; (onto i).subsingleton)
    (fun i => have := s.finite i; .of_surjective (v i) (onto i))
    (fun i => have := s.projective i; .of_split _ _ (e i))

end

namespace Floor

variable {F : Floor A}

def downH (F : Floor A) (p i : ℤ) : (F.cut (p+1)).H i →ₗ[A] (F.cut p).H i :=
  (F.down p).HLinear (F.linear' p) i

def grMap (F : Floor A) (p i : ℤ) : (F.cut p).H i →ₗ[A] (F.gr p).H i :=
  (Cx.cone.ι (F.down p)).HLinear Cx.cone.linear_ι i

namespace Fitted

variable (h : F.Fitted)
include h

lemma step_split (p i : ℤ) : ∃ g, g ∘ₗ F.downH p i = LinearMap.id := by
  obtain ⟨f, e⟩ := h.split (p+1) i
  refine ⟨f ∘ₗ F.incH p i, ?_⟩
  rw [LinearMap.comp_assoc, ← e]
  congr 1
  apply LinearMap.ext
  intro x
  change ((F.inc p).H i).comp ((F.down p).H i) x = _
  rw [← Cx.Hom.comp_H, h.le]
  rfl

lemma inj (p i : ℤ) : Function.Injective (F.downH p i) :=
  let ⟨_, e⟩ := h.step_split p i
  LeftInverse.injective (LinearMap.congr_fun e)

-- Cf. OAI.NumberTheory.Transcendence.PeriodRelations.Ogus.Degeneration
lemma onto (p i : ℤ) : Surjective (F.grMap p i) := by
  intro x
  have l := Cx.cone.les (F.down p)
  apply (l.right rfl x).mp
  apply h.inj
  rw [map_zero]
  exact (l.left rfl).apply_apply_eq_zero x

omit h in
lemma exact_pair (p i : ℤ) : Function.Exact (F.downH p i) (F.grMap p i) :=
  (Cx.cone.les _).mid i

variable [IsDomain A]

lemma cut (s : BoundedCohomology A F.total) (p) : BoundedCohomology A (F.cut p) :=
  s.of_retract (fun i => ⟨_, h.split p i⟩)

lemma grade (s : BoundedCohomology A F.total) (p) : BoundedCohomology A (F.gr p) := by
  refine (h.cut s p).of_retract fun i => ?_
  obtain ⟨f, e⟩ := (((exact_pair p i).split_tfae (h.inj p i)
    (h.onto p i)).out 2 1).mp (h.step_split p i)
  exact ⟨f, _, e⟩

lemma rank (s : BoundedCohomology A F.total) (p i : ℤ) :
    finrank A ((F.gr p).H i) + finrank A ((F.cut (p+1)).H i) =
      finrank A ((F.cut p).H i) := by
  have := (h.cut s p).finite i
  rw [← ((exact_pair p i).linearEquivOfSurjective (h.onto p i)).finrank_eq,
      (LinearEquiv.ofInjective _ (h.inj p i)).finrank_eq]
  exact Submodule.finrank_quotient_add_finrank _

omit [IsDomain A] in
lemma low_grade (p : ℤ) (hp : p < 0) (i : ℤ) : Subsingleton ((F.gr p).H i) := by
  have := h.low hp.le
  have other := h.low (show p+1 ≤ 0 by omega)
  rw [← h.le] at other
  exact (Cx.cone.acyclic_iff.mpr (this.cancel_left other)) i

lemma settle (s : BoundedCohomology A F.total) : F.Settled := by
  refine ⟨h, s, h.cut s, h.grade s, fun i => ?_⟩
  obtain ⟨l, z⟩ := h.high i
  let b := l.toNat
  refine ⟨Finset.Ico (-b : ℤ) b, ?_, ?_⟩
  · intro p hp
    rw [Finset.mem_Ico] at hp
    by_cases hp' : p < 0
    · exact h.low_grade _ hp' _
    · have := z p (by omega)
      exact (h.onto p i).subsingleton
  · have := z b (by omega)
    rw [← Int.ofNat_inj, Nat.cast_sum,
        ← (LinearEquiv.ofBijective (F.incH (-b) i) (h.low (by omega) i)).finrank_eq]
    have t := Finset.sum_Ico_int_sub b fun p => (finrank A ((F.cut p).H i) : ℤ)
    rw [show finrank A ((F.cut b).H i) = 0 from finrank_zero_of_subsingleton,
      Nat.cast_zero, sub_zero] at t
    rw [← t]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← h.rank s]; omega

end Fitted
end Floor

/-! ## Perfect BC -/

section
variable [Algebra A B]

lemma level {X Y : Cx.{0}} [X.Scalar A] [Y.Scalar B]
    (s : BoundedCohomology A X) {f : X ⟶ₖ Y} (h : f.RBC (algebraMap A B)) :
    Level A B f := by
  have hb := h.hbc (.inr fun i => have := s.projective i; inferInstance)
  refine ⟨h.semi, hb.isBC, fun {i r} hr => ?_⟩
  have b := hb.isBC i
  let u := r.codRestrict (X.cycleSub A i) (fun x => (hr x).1)
  obtain ⟨t, ht⟩ := b.exists_lift ((f.cycleMap h.semi i).comp u)
  have e : (Y.clLinear B i).comp t = LinearMap.id := by
    apply b.ext
    intro x
    rw [LinearMap.comp_apply, ht, LinearMap.comp_apply,
        ← f.H_clLinear h.semi]
    rw [show X.clLinear A i (u x) = x from (hr x).2]
    rfl
  refine ⟨(Y.cycleSub B i).subtype ∘ₗ t ∘ₗ b.equiv.toLinearMap,
    fun x => ?_, fun y => (t (b.equiv y)).property, ?_⟩
  · change (t (b.equiv _)).val = _
    rw [b.equiv_apply, ht]
    rfl
  · convert b.equiv.bijective using 1
    exact funext fun y => LinearMap.congr_fun e (b.equiv y)

open Cx.cone in
lemma pull {F : Floor A} {G : Floor B} (s : F.Settled)
    (l : Floor.Link F G) (t : l.total.RBC (algebraMap A B))
    (h : ∀ p, (l.cut p).RBC (algebraMap A B)) :
    Floor.Pulled l := by
  refine ⟨level s.total t, fun p => level (s.cut p) (h p),
    fun p => level (s.gr p) ?_⟩
  exact (shortExact _).mid_rbc (shortExact _)
    linear_ι linear_π linear_ι linear_π (map_ι ..).symm (π_map ..)
    (h _) (semilinear_map _ _ _ (h _).semi (h _).semi) ((h _).shift _)

end

/-! ## The log calculation -/

open Geo CategoryTheory AlgebraicGeometry Cell
open OAI.NumberTheory.Transcendence.PeriodRelations LogCharts Marked LogRecipe
open LogFam DiffSpace
open OAI.NumberTheory.Transcendence.PeriodSystems.FilteredComparison
open MarkedSystems

attribute [local irreducible] coh cohNat Cx.Hom.H
  DiffSpace.derived derivedF incF leF LogFam.space
  LogFam.Map.space LogFam.spaceScalar

lemma fitted {X : Cell (SNC A)} (s : FilteredBundle X) : (deck X).Fitted where
  le p :=
    have h : p ≤ p+1 := by omega
    (X.cohNat_comp (Loginc _ p) (Logle _ h)).symm.trans
      (congrArg X.cohNat (Loginc_le h))
  low hp := X.qiso_cohNat fun _ => Loginc_qiso hp _
  high i := by
    -- As in FD_eq_bot_of_lt
    obtain ⟨l, h⟩ := (Set.finite_range fun a => i+1 - X.deg a).bddAbove
    refine ⟨l, fun p hp => ?_⟩
    have : (X.coh (LogF A p)).IsGE (i+1) :=
      X.coh_isGE fun a j hj => LogF_isGE p _ j
        (hj.trans_le ((h (Set.mem_range_self a)).trans hp))
    exact this.H i (by omega)
  split := s.split

variable {H : Hall}
variable [Mixed] [Betti.StiffGeometry] [EvalFacts]

public theorem settled (X : Cell (SNC H.A)) : (deck X).Settled := by
  have s := filteredBundle_of_smooth X (algebraMap H.E ℂ)
  have := IsRegularRing.of_smooth H.E H.A
  refine (fitted s).settle (slat ?_ s.finite s.projective)
  have b := Filter.eventually_cofinite.mp (finite X).cofinite
  exact ⟨b.toFinset, fun _ hn => of_not_not (fun h => hn (b.mem_toFinset.mpr h))⟩

attribute [local instance] along_scalar Cx.ScalarF.comp'

variable [Algebra H.A B] {J : Type 1} [Category.{0} J]

public theorem pulled (X : Cell (SNC H.A)) (U : SNC H.A ⥤ J)
    {Y : J ⥤ LogFam (.units (Sp B))}
    (g : DMap (U ⋙ Y) (SnPair.log (Sp H.A))
      (LogSch.unitsMap (Sp.map (algebraMap H.A B)))) (h : g.IsBC) :
    Floor.Pulled (link X U g) := by
  have := IsRegularRing.of_smooth H.E H.A
  -- Adapting LogCharts.rbc
  have r {F} (hF : IsDR F) :
      (X.cohAlong (Q := LogFam.eval F Y) U (g.eval F)).RBC (algebraMap H.A B) := by
    have : IsIso (𝟙 (Sp H.A)) := by exact ⟨⟨𝟙 _, Category.id_comp _, Category.id_comp _⟩⟩
    have : IsIso (𝟙 (Sp B)) := by exact ⟨⟨𝟙 _, Category.id_comp _, Category.id_comp _⟩⟩
    have t := EvalFacts.eval_rbc hF (algebraMap H.A B) (𝟙 (Sp H.A)) (𝟙 (Sp B)) (f := g)
      (fun x => (flat x).admissible) (fun x => inferInstanceAs (IsSFT x.bar.π))
      h ((Category.comp_id _).trans (Category.id_comp _).symm) (.inr flat)
    exact X.rbc_cohAlong _ _ fun _ => t _
  exact pull (settled X) _ (r .all) fun p => r (.cut p)

public theorem regular (X : Cell (SNC H.A)) [IsRegularRing B] :
    Floor.Pulled (projection X (algebraMap H.A B)) := by
  have := IsRegularRing.of_smooth H.E H.A
  exact pulled X _ (SnPair.logBase _) ⟨LogSch.unitsMap_strict _, fun x => cart_isBC x _⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.FilteredBundleTheory
