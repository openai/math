module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ClosingPaths
public import OAI.NumberTheory.Transcendence.Groups.Affine.Twist
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.LoopRestriction
import OAI.NumberTheory.Transcendence.PeriodSystems.EtalePathAutomorphisms
import OAI.NumberTheory.Transcendence.Shared.SmoothNormal
import OAI.NumberTheory.Transcendence.Geo.RET.Removal
import Mathlib.LinearAlgebra.Countable
import all OAI.NumberTheory.Transcendence.PeriodSystems.FilteredComparison.Algebraization

/-!
# Generic paths

Wrappers using PeriodSystems.EtalePathAutomorphisms and PeriodSystems.FilteredComparison.Algebraization for SampleSpaces.
Also adaptation of the earlier compactness argument for étale transport (`compact_test`);
compare the earlier formalization of Kummer transport.
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

namespace Hall
open Groups AlgebraicGeometry Function

variable (H : Hall)

lemma countable_dawn : Countable H.E :=
  Finsupp.Countable.of_moduleFinite (R := ℚ)

/-- Density of generic points. -/
public theorem dense_injective : Dense {x : H.Pt | Injective x} := by
  let := H.countable_dawn
  obtain ⟨σ,h,e⟩ := OAI.NumberTheory.Transcendence.PeriodSystems.FilteredComparison.exists_wide_over
    (RingHom.id H.E) (algebraMap H.E ℂ)
  change σ = algebraMap H.E ℂ at e
  subst σ
  exact h.generic.1

public theorem dense_loc_injective :
    Dense {s : H.Mark | Injective (H.loc s)} :=
  H.dense_injective.preimage H.covering.isOpenMap

/-- Every Route between generic points comes from an automorphism. -/
public theorem via_full {x y : H.Pt} (hx : Injective x) (hy : Injective y)
    (r : H.Route x y) :
    ∃ (σ : GalC) (c : ∀ a, σ (x a) = y a), H.via σ.toRingHom c = r := by
  have seat_eq (z : H.Pt) : (H.seat z).toRingHom = z.toRingHom := Sp.toRingHom_pt _
  have := H.countable_dawn
  have : Smooth (Sp.map (algebraMap H.E H.A)) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.smooth_algebraMap.mpr inferInstance)
  have := Sp.countable_ring (Sp.map (algebraMap H.E H.A))
  have := Shared.isIntegrallyClosed_of_smooth H.E H.A
  obtain ⟨σ,h,rfl⟩ := OAI.NumberTheory.Transcendence.PeriodSystems.exists_automorphism_of_etalePath (H.seat x) (H.seat y)
    (by rw [seat_eq]; exact hx) (by rw [seat_eq]; exact hy) r
  refine ⟨σ,?_,rfl⟩
  unfold OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.Changes at h
  rw [seat_eq, seat_eq] at h
  exact DFunLike.congr_fun h

end Hall

open Filter _root_.Topology Matrix

variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ ℂ} [IsAlgClosed K] {D : Desk K}
  {n : Type} [DecidableEq n] [Fintype n]

/-- Forcing a property on transport matrices after refinement. -/
public theorem ArithmeticSystem.eventually_tr [Calendar] (X : ArithmeticSystem p D n) (P : GL n ℚ_[p] → Prop)
    (h : ∀ᶠ r : D.Anchor in 𝓝 1, P (X.onAnchor r)) :
    ∀ᶠ D' : Desk K in atTop, ∀ (i : D ≤ D') (s t : D'.Mark) (r : D'.Route (D'.loc s) (D'.loc t)),
      P ((X.pull (Desk.arrow i)).tr s t r) := by
  filter_upwards [D.eventually_loops D.loc_zero h] with D' hh i s t r
  rw [← onAnchor_moor]
  let f := Desk.arrow i
  let q := D'.moor s t r
  suffices ∀ z : D.Mark, z = D.zero →
      ∀ e : f.pt (D'.loc D'.zero) = D.loc z, P (X.tr z z (f.send e e q)) from
    this _ (Desk.arrow_zero i) (f.loc_lift D'.zero).symm
  rintro z rfl e
  exact hh i _ D'.loc_zero e q

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
