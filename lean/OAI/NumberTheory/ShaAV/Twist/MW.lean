module

public import OAI.NumberTheory.ShaAV.Twist.Conclusion
import OAI.NumberTheory.ShaAV.Twist.WeakMW
import OAI.NumberTheory.ShaAV.Metric.Northcott

/-!
# Mordell-Weil for point actions

Combine the finite-level and height inputs, passing to a standard embedding.
-/

public section
noncomputable section
namespace SAV

open OAI.NumberTheory.ShaFiniteness

variable [MetricKit] [TorusKit] {F : Amb} [NumberField F]

lemma AV.module_finite_standard (X : AV) [X.Standard] (d : X.Defined F) :
    Module.Finite ℤ ((X.auto d).fixed F) := by
  have := d.algebraic
  have rat (x : (X.auto d).fixed F) : X.Rat F x.val :=
    (X.auto_defined_of_le d le_rfl).mp x.property
  refine (X.cheapSplit d).levelFinite.module_finite (X.auto_regular d)
    (fun x => X.height x.val)
    (fun x => X.height_nonneg (rat x).alg)
    (fun x y => X.height_parallelogram (rat x).alg (rat y).alg) ?_
  intro b
  exact ((X.northcott F b).preimage Subtype.val_injective.injOn).subset
    (fun x hx => ⟨rat x, hx⟩)

theorem GAction.module_finite [ReembedKit] {Z : Type*} [AddCommGroup Z]
    (A : GAction F Z) (X : AV) (d : X.Defined F) (f : Z ≃+ X)
    (hf : ∀ g z, f (A.act g z) = X.act g.val (f z)) :
    Module.Finite ℤ (A.fixed F) := by
  obtain ⟨Y, _, d', e, he⟩ := A.via_standard X d f hf
  exact module_finite_of_injective le_rfl (Y.module_finite_standard d') e e.injective he

end SAV
