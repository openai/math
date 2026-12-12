module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedBase
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.Order.Filter.AtTopBot.Finite
import OAI.Topology.ChartRestriction
import OAI.NumberTheory.Transcendence.Geo.An.SolDense
import OAI.NumberTheory.Transcendence.Geo.An.Smooth
import OAI.NumberTheory.Transcendence.Curves.Paths.TopRealize

/-!
# Marks; desks

Unconditional covering-space API for SampleSpaces.
Then syntax for compatible spreads: directions in which to refine the base,
generically anchored, for a fixed finite-trdeg field of definition.

Uses/adapts IteratedPeriods (IteratedPeriods.SpreadCover, PeriodSystems.AnalyticBase, ...).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

namespace Hall

open AlgebraicGeometry
open scoped TensorProduct

variable (H : Hall)

instance : ConnectedSpace H.Pt := by
  let e := Algebra.TensorProduct.comm H.E ℂ H.A
  let := H.geometric ℂ
  let : IsDomain (ℂ ⊗[H.E] H.A) := e.injective.isDomain _
  let g : Sol (RingHom.id ℂ) (ℂ ⊗[H.E] H.A) ≃ₜ H.Pt :=
    Sol.tensorHomeomorph (σ := RingHom.id ℂ)
  have : PreconnectedSpace (Sol (RingHom.id ℂ) (ℂ ⊗[H.E] H.A)) :=
    Sol.preconnected_sol
  have := g.surjective.denseRange.preconnectedSpace g.continuous
  exact ⟨⟨H.a⟩⟩

instance : StronglyLocallyContractibleSpace H.Pt := by
  let e := (Sol.ptHomeo (algebraMap H.E ℂ) H.A).toOpenPartialHomeomorph
  have : Smooth (Sp.map (algebraMap H.E H.A)) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.smooth_algebraMap.mpr inferInstance)
  exact OAI.Topology.stronglyLocallyContractibleSpace_of_charts.{0} (fun _ =>
    ⟨_, _, Analytic.CManifold.slc _, e, Set.mem_univ _⟩)

instance : PathConnectedSpace H.Pt := .of_locallyPathConnectedSpace

lemma covering : IsCoveringMap H.loc := H.mark_properties.1

lemma surjective : Function.Surjective H.loc := H.mark_properties.2.1

instance : SimplyConnectedSpace H.Mark := H.mark_properties.2.2

-- Port as in IteratedPeriods.SpreadCover.
instance : StronglyLocallyContractibleSpace H.Mark :=
  OAI.Topology.stronglyLocallyContractibleSpace_of_charts.{0} fun x =>
    let ⟨e, h, _⟩ := H.covering.isLocalHomeomorph x
    ⟨_, _, inferInstance, e, h⟩

end Hall

section

variable {H J : Hall}

theorem Hom.through (f : Hom H J) (s : H.Mark) (t : J.Mark)
    (e : f.pt (H.loc s) = J.loc t) :
    ∃ g : Pass H J, g.toHom = f ∧ g.lift s = t := by
  obtain ⟨l, ⟨he, he'⟩, -⟩ :=
    J.covering.existsUnique_continuousMap_lifts (f.pt.comp H.loc) s t e.symm
  exact ⟨⟨f,l,congrFun he'⟩,rfl,he⟩

theorem Hom.exists_pass (f : Hom H J) : ∃ g : Pass H J, g.toHom = f := by
  obtain ⟨t,e⟩ := J.surjective (f.pt (H.loc H.zero))
  obtain ⟨g,h,-⟩ := f.through H.zero t e.symm
  exact ⟨g,h⟩

theorem Hom.Anchored.exists_pointed {f : Hom H J} (h : f.Anchored) :
    ∃ g : Pass H J, g.toHom = f ∧ g.Pointed :=
  f.through H.zero J.zero (by rw [H.loc_zero,J.loc_zero,h])

theorem Pass.eq {f g : Pass H J} (e : f.toHom = g.toHom)
    (s : H.Mark) (d : f.lift s = g.lift s) : f = g := by
  have l : f.lift = g.lift :=
    (J.covering.existsUnique_continuousMap_lifts (g.pt.comp H.loc) s _ (g.loc_lift s)).unique
      ⟨d, funext fun t => (f.loc_lift t).trans (by rw [e]; rfl)⟩ ⟨rfl,funext g.loc_lift⟩
  cases f; cases g; cases e; cases l; rfl

end

/-- Generically anchored spread in the field K.
Uses the embedding `val` of the smooth affine algebra in K.
“K algebraic over the fraction field” is written
as algebraic over the domain itself. -/
structure Desk (K : IntermediateField ℚ ℂ) extends Hall where
  val : A →+* K
  inj : Function.Injective val
  eq (r) : (val r : ℂ) = a r
  algebraic : letI := val.toAlgebra; Algebra.IsAlgebraic A K

namespace Desk

variable {K : IntermediateField ℚ ℂ}

instance : CoeOut (Desk K) Hall where coe := toHall

/-- Order by pointed étale refinement. -/
instance : Preorder (Desk K) where
  le D D' := ∃ g : Pass D' D, g.Pointed ∧ g.ψ.Etale
  le_refl D := ⟨.id D, .id, .of_bijective Function.bijective_id⟩
  le_trans _ _ _ := by
    rintro ⟨g,h,e⟩ ⟨f,k,d⟩
    exact ⟨g.comp f, h.comp k, RingHom.Etale.stableUnderComposition _ _ e d⟩

lemma generic (D : Desk K) : Function.Injective D.a :=
  fun r s e => D.inj (Subtype.ext (by rw [D.eq, D.eq, e]))

variable {D D' D'' : Desk K}

lemma le_iff : D ≤ D' ↔ ∃ g : Pass D' D, g.Pointed ∧ g.ψ.Etale := Iff.rfl

/-- Transition morphism. -/
def arrow (h : D ≤ D') : Pass D' D := (le_iff.mp h).choose

lemma pointed (h : D ≤ D') : (arrow h).Pointed :=
  (le_iff.mp h).choose_spec.1

lemma etale (h : D ≤ D') : (arrow h).ψ.Etale :=
  (le_iff.mp h).choose_spec.2

@[simp] lemma arrow_zero (h : D ≤ D') : (arrow h).lift D'.zero = D.zero := pointed h

@[simp] lemma arrow_val (h : D ≤ D') (r) :
    D'.val ((arrow h).ψ r) = D.val r := by
  apply Subtype.ext
  rw [D'.eq, D.eq, ← Hom.pt_apply, (pointed h).anchored]

@[simp] lemma val_comp (h : D ≤ D') :
    D'.val.comp (arrow h).ψ = D.val := RingHom.ext (arrow_val _)

theorem hom_eq {J : Hall} {f g : Hom D J} (h : f.pt D.a = g.pt D.a) : f = g :=
  Hom.ext (RingHom.ext fun r => D.generic (DFunLike.congr_fun h r))

theorem pass_eq {J : Hall} {f g : Pass D J} (h : f.lift D.zero = g.lift D.zero) :
    f = g := by
  refine Pass.eq (hom_eq ?_) _ h
  rw [← D.loc_zero, ← f.loc_lift, ← g.loc_lift, h]

@[simp] lemma arrow_refl : arrow (le_refl D) = Pass.id D :=
  pass_eq (arrow_zero _)

lemma arrow_trans (h : D ≤ D') (e : D' ≤ D'') :
    arrow (h.trans e) = (arrow h).comp (arrow e) :=
  pass_eq (by simp)

end Desk

open Cardinal Filter

/-- Package of facts on desks. -/
class Calendar : Prop where
  nonempty (K) : Nonempty (Desk K) ↔ Algebra.trdeg ℚ K < ℵ₀
  countable {K} (D : Desk K) : Countable K
  directed {K} : IsDirectedOrder (Desk K)
  value {K} (D : Desk K) (x : K) : ∃ D' ≥ D, ∃ a, D'.val a = x
  through {K} (D : Desk K) (H : Hall) (s : H.Mark)
      (h : ∀ a, H.loc s a ∈ K) :
    ∃ D' ≥ D, ∃ f : Pass D' H, f.lift D'.zero = s

attribute [instance] Calendar.directed

namespace Desk

variable [Calendar] {K : IntermediateField ℚ ℂ}

lemma eventually_value (x : K) : ∀ᶠ D : Desk K in atTop, ∃ a, D.val a = x := by
  cases isEmpty_or_nonempty (Desk K)
  · exact Eventually.of_forall isEmptyElim
  obtain ⟨D,-,a,ha⟩ := Calendar.value (Classical.ofNonempty) x
  filter_upwards [eventually_ge_atTop D] with E h
  exact ⟨_, (arrow_val h a).trans ha⟩

lemma eventually_through (H : Hall) (s : H.Mark) (h : ∀ a, H.loc s a ∈ K) :
    ∀ᶠ D : Desk K in atTop, ∃ f : Pass D H, f.lift D.zero = s := by
  cases isEmpty_or_nonempty (Desk K)
  · exact Eventually.of_forall isEmptyElim
  obtain ⟨D,-,f,e⟩ := Calendar.through (Classical.ofNonempty) H s h
  filter_upwards [eventually_ge_atTop D] with E g
  exact ⟨f.comp (arrow g), by simp [e]⟩

/-- A small tower already suffices to cover K. -/
theorem schedule (D : Desk K) :
    ∃ u : ℕ → Desk K, u 0 = D ∧ Monotone u ∧ ∀ x, ∃ i a, (u i).val a = x := by
  let := Calendar.countable D
  obtain ⟨x,hx⟩ := exists_surjective_nat K
  choose f hf hg using (fun (i : ℕ) (E : Desk K) => Calendar.value E (x i))
  refine ⟨Nat.rec D f, rfl, monotone_nat_of_le_succ (fun i => hf i _), ?_⟩
  intro a
  obtain ⟨i,rfl⟩ := hx a
  exact ⟨i+1,hg i _⟩

end Desk

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
