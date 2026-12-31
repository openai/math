module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Algebra.Category.Grp.Injective

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Parting

open Filter Topology

variable {A B : Type} [CommGroup A] [CommGroup B]

private theorem extend (f : A →* B) (ψ : A →* Circle) (h : f.ker ≤ ψ.ker) :
    ∃ χ : B →* Circle, ∀ x, χ (f x) = ψ x := by
  let e : ℝ →+ Additive Circle :=
    ⟨⟨fun t ↦ Additive.ofMul (Circle.exp t), Circle.exp_zero⟩, Circle.exp_add⟩
  let : DivisibleBy (Additive Circle) ℤ :=
    Function.Surjective.divisibleBy e (fun z ↦ Circle.exp_surjective z.toMul)
      (fun _ _ ↦ map_zsmul e _ _)
  have := (Module.Baer.of_divisible (Additive Circle)).injective
  let g := f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective
    ⟨ψ, by rw [f.ker_rangeRestrict]; exact h⟩
  obtain ⟨u, hu⟩ := Module.Injective.out f.range.subtype.toAdditive.toIntLinearMap
    (fun _ _ h ↦ Subtype.ext h) g.toAdditive.toIntLinearMap
  let χ : B →* Circle := MonoidHom.toAdditive.symm u.toAddMonoidHom
  refine ⟨χ, fun x ↦ ?_⟩
  calc
    χ (f x) = g (f.rangeRestrict x) := hu (Additive.ofMul (f.rangeRestrict x))
    _ = ψ x := by simp [g]

variable [TopologicalSpace A] [TopologicalSpace B] [IsTopologicalGroup B]

public theorem extend_open (f : A →* B) (hf : IsOpenMap f)
    (ψ : A →ₜ* Circle) (h : f.ker ≤ ψ.ker) :
    ∃ χ : B →ₜ* Circle, ∀ x, χ (f x) = ψ x := by
  obtain ⟨χ, e⟩ := extend f ψ.toMonoidHom h
  refine ⟨⟨χ, ?_⟩, e⟩
  apply continuous_of_continuousAt_one χ
  rw [← map_one f]
  refine Tendsto.mono_left ?_ (hf.nhds_le _)
  rw [tendsto_map'_iff, e, show χ ∘ f = ψ from funext e]
  exact ψ.continuous.continuousAt

end OAI.NumberTheory.Langlands.GaloisReciprocity.Parting
