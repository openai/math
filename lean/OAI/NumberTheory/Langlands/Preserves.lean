module

public import OAI.NumberTheory.Langlands.Rack.Defs
public import OAI.NumberTheory.Langlands.LMS.SolarDefs

/-!
# Preserving joint Jensen tests

Interface used in propagating tests through the Gaussian lift construction.
Here we focus on *centered* inputs (since Gaussian-stage jumps specifically
transfer these), and work with topological comparisons (tight mean and
continuous data), so that tests will pass through limits.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands

/-- A test with tight mean and continuous shifts. -/
structure JensenTest.Regular {Ω : Type*} [TopologicalSpace Ω] (J : JensenTest Ω) :
    Prop where
  tight : J.source.Tight
  continuous {h} : h ∈ J.h → Continuous h

namespace Rack

variable {C D E : Ac}
  [Tensor C] [Rows C] [Tensor D] [Rows D] [Tensor E] [Rows E]

/-- Joint tests with continuous, centered generators. -/
structure Sound {Ω : Type*} [TopologicalSpace Ω] (J : JensenTest Ω)
    (S : LMS C) (g : Gens S Ω) : Prop extends Joint J S g where
  continuous {A} {x} : x ∈ g A → Continuous x
  centered {A} {x} : x ∈ g A → ∀ s, S.Centered (x s)

/-- The point map `f` transports joint tests of the centered, continuous sort.

Sample types are taken in universe 0 (sufficient here). -/
def Preserves (S : LMS C) (T : LMS D)
    (row : Row C → Row D) (f : ∀ {A}, S A → T (row A)) : Prop :=
  ∀ ⦃Ω : Type⦄ [TopologicalSpace Ω] ⦃J : JensenTest Ω⦄, J.Regular →
    ∀ ⦃g : Gens S Ω⦄, Sound J S g →
      ∃ g', Sound J T g' ∧ ∀ ⦃A⦄ ⦃x⦄, x ∈ g A → (fun s ↦ f (x s)) ∈ g' _

lemma Preserves.id (S : LMS C) : Preserves S S (fun A ↦ A) (fun x ↦ x) :=
  fun _ _ _ _ g hg ↦ ⟨g, hg, fun _ _ hx ↦ hx⟩

variable {S : LMS C} {T : LMS D} {U : LMS E}
  {r : Row C → Row D} {f : ∀ {A}, S A → T (r A)}
  {r' : Row D → Row E} {f' : ∀ {A}, T A → U (r' A)}

lemma Preserves.trans (h : Preserves S T r f) (h' : Preserves T U r' f') :
    Preserves S U (fun A ↦ r' (r A)) (fun x ↦ f' (f x)) := by
  intro _ _ _ hJ _ hg
  obtain ⟨_, hk, hk'⟩ := h hJ hg
  obtain ⟨_, hl, hl'⟩ := h' hJ hk
  exact ⟨_, hl, fun _ _ hx ↦ hl' (hk' hx)⟩

end Rack

end OAI.NumberTheory.Langlands
