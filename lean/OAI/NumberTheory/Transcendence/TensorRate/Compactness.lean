module

public import OAI.NumberTheory.Transcendence.TensorRate.Rank

/-!
# Topology

Adapted from pointwise topology on TensorPrice prices in
Schanuel.TensorPrice.Basic.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.TensorRate

open Tensor
open OAI.NumberTheory.Transcendence.Schanuel TensorPrice
open scoped Classical

namespace Point

open Topology

variable {K S : Type} [Field K]

lemma continuous_eval (x) : Continuous (fun p : Point K S => p x) :=
  (continuous_apply x).comp continuous_subtype_val

lemma continuous_of {A : Type*} [TopologicalSpace A] {f : A → Point K S}
    (h : ∀ x, Continuous (fun a => f a x)) : Continuous f :=
  IsInducing.subtypeVal.continuous_iff.mpr (continuous_pi h)

instance : T2Space (Point K S) := inferInstanceAs (T2Space {p : Obj K S → ℝ // IsPoint p})

lemma closed : IsClosed {p : Obj K S → ℝ | IsPoint p} := by
  rw [← closure_subset_iff_isClosed]
  intro q h
  have aux (E : Set _) (hc : IsClosed E) (hs : {p | IsPoint p} ⊆ E) : q ∈ E :=
    closure_minimal hs hc h
  have e (x) : Continuous (fun p : Obj K S → ℝ => p x) := continuous_apply x
  exact {
    zero := aux {p | p 0 = 0} (isClosed_eq (e _) continuous_const) (fun _ g => g.zero)
    one := aux {p | p 1 = 1} (isClosed_eq (e _) continuous_const) (fun _ g => g.one)
    nonneg := fun x =>
      aux {p | 0 ≤ p x} (isClosed_le continuous_const (e _)) (fun _ g => g.nonneg _)
    mul := fun x y =>
      aux {p | p (x*y) = p x * p y}
        (isClosed_eq (e _) ((e x).mul (e y))) (fun _ g => g.mul _ _)
    res := fun {x y} hxy =>
      aux {p | p y ≤ p x} (isClosed_le (e y) (e x)) (fun _ g => g.res hxy)
    direct := fun L t hr =>
      aux {p | p (Raw.of L (∑ j, t j)).obj = ∑ j, p (Raw.of L (t j)).obj}
        (isClosed_eq (e _) (continuous_finsetSum _ (fun _ _ => e _)))
        (fun _ g => g.direct L t hr)
  }

lemma compact [Finite S] [Nonempty S] : IsCompact {p : Obj K S → ℝ | IsPoint p} :=
  (isCompact_univ_pi fun x => isCompact_Icc (a := (0 : ℝ)) (b := tensorRank x))
    |>.of_isClosed_subset closed fun p hp _ _ =>
      ⟨hp.nonneg _,(show Point K S from ⟨p,hp⟩).le_rank _⟩

instance [Finite S] [Nonempty S] : CompactSpace (Point K S) := isCompact_iff_compactSpace.mp compact

end Point

end OAI.NumberTheory.Transcendence.TensorRate
