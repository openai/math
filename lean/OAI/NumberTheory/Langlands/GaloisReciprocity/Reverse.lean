module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Reverse.Model
import OAI.NumberTheory.Langlands.GaloisReciprocity.Reverse.Integral
import OAI.NumberTheory.Langlands.GaloisReciprocity.Reverse.Expansion
import OAI.NumberTheory.Langlands.TranslatesScalar
import OAI.NumberTheory.Langlands.FRep.ScalarBasic
import OAI.NumberTheory.Langlands.FRep.Basic

/-!
# Reverse traces (Paper 8)

The result holds for any topological group and a Hausdorff algebraically closed target
field K of characteristic zero (a topological ring). We allow f to be defined over a
smaller field L with K/L algebraic. `reverse` for a group, `reverse_quotient` when
the observable lives on a bigger group but factors through a quotient.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Reverse

open FRep Module

variable {L K G H : Type} [Field L] [Field K] [Algebra L K] [Group G] [Group H]

/-- Power sums condition at one element. -/
def Powers (n : ℕ) (f : G → K) (g : G) : Prop :=
  ∃ b : Fin n → K, (∀ i, b i ≠ 0) ∧
    ∀ j : ℕ, 1 ≤ j → f (g ^ j) = ∑ i, b i ^ j

variable (K) in
/-- Conclusion of the reverse traces lemma: expansion and dimension, finite field of
definition, full image algebra and nondegenerate trace pairing. -/
def Recovered [TopologicalSpace K] [TopologicalSpace G]
    (f : G → L) (r : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (V : I → FRep K G) (u : I → K),
    Packet (algebraMap L K ∘ f) r V u ∧ HasFiniteModel f r V u

/-- Inflating along a quotient preserves the translate space up to linear equivalence. -/
theorem inflate (p : H →* G) (hp : Function.Surjective p) (f : G → L) :
    Nonempty (translateSpan f ≃ₗ[L] translateSpan (f ∘ p)) := by
  let m : (G → L) →ₗ[L] (H → L) := LinearMap.pi fun x => LinearMap.proj (p x)
  have inj : Function.Injective m := by
    intro u v e
    funext g
    obtain ⟨x, rfl⟩ := hp g
    exact congrFun e x
  have t (x : H) : m (rightTranslate (p x) f) = rightTranslate x (f ∘ p) := by
    funext y
    exact (congrArg f (map_mul p y x)).symm
  have eq : (translateSpan f).map m = translateSpan (f ∘ p) := by
    rw [translateSpan, translateSpan, Submodule.map_span]
    congr 1
    ext
    constructor
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
      obtain ⟨x, rfl⟩ := hp g
      exact ⟨x, (t x).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨_, ⟨_, rfl⟩, t x⟩
  rw [← eq]
  exact ⟨Submodule.equivMapOfInjective m inj _⟩

variable [TopologicalSpace G] [IsTopologicalGroup G]
  [IsAlgClosed K] [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]
  [CharZero K] [Algebra.IsAlgebraic L K]

theorem reverse {f : G → L} (h : FiniteTranslates f)
    (hc : ∀ x y, f (x * y) = f (y * x)) (c : Continuous (algebraMap L K ∘ f))
    (n : ℕ) {D : Set G} (hd : Dense D)
    (power : ∀ g ∈ D, Powers n (algebraMap L K ∘ f) g) :
    Recovered K f (finrank L (translateSpan f)) := by
  have h' := h.map (algebraMap L K)
  have s := semisimple_powers c h' n hd power
  obtain ⟨I, fi, V, u, p, em⟩ := packet h'
    (fun x y => congrArg (algebraMap L K) (hc x y)) s (h'.isContinuous_iff.mpr c)
  have dim : finrank L (translateSpan f) = (translateRep h').dim := by
    rw [← (translateRep_map h _).dim, dim_map]
    rfl
  rw [dim]
  exact ⟨I, fi, V, u, p, p.model_exists h' em⟩

theorem reverse_quotient [TopologicalSpace H]
    (p : H →* G) (hp : Topology.IsQuotientMap p)
    {f : H → L} (f' : G → L) (e : f = f' ∘ p)
    (h : FiniteTranslates f)
    (hc : ∀ x y, f (x * y) = f (y * x)) (c : Continuous (algebraMap L K ∘ f))
    (n : ℕ) {D : Set G} (hd : Dense D)
    (power : ∀ g ∈ D, Powers n (algebraMap L K ∘ f') g) :
    Recovered K f' (finrank L (translateSpan f)) := by
  subst f
  obtain ⟨r⟩ := inflate p hp.surjective f'
  rw [← r.finrank_eq]
  unfold FiniteTranslates at h
  refine reverse (r.symm.finiteDimensional) ?_ (hp.continuous_iff.mpr c) n hd power
  intro x y
  obtain ⟨x, rfl⟩ := hp.surjective x
  obtain ⟨y, rfl⟩ := hp.surjective y
  rw [← map_mul, ← map_mul]
  exact hc x y

end OAI.NumberTheory.Langlands.GaloisReciprocity.Reverse
