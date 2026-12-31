module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Algebra.Category.Grp.Injective

/-!
# Extending an abstract circle character
-/

public section

namespace OAI.RepresentationTheory.Langlands.SCusp

lemma signal {G : Type} [CommGroup G] (S : Subgroup G) (f : S →* Circle) :
    ∃ q : G →* Circle, ∀ x : S, q x = f x := by
  let e : ℝ → Additive Circle := fun x => Additive.ofMul (Circle.exp x)
  have he : Function.Surjective e := Circle.exp_surjective
  let : DivisibleBy (Additive Circle) ℤ := he.divisibleBy e (fun x n => by
    change Circle.exp _ = Circle.exp x ^ n
    rw [zsmul_eq_mul, Circle.exp_intCast_mul])
  have : Module.Injective ℤ (Additive Circle) :=
    (Module.Baer.of_divisible _).injective
  obtain ⟨q,hq⟩ := Module.Injective.out
    S.subtype.toAdditive.toIntLinearMap (fun _ _ h => Subtype.ext h)
    f.toAdditive.toIntLinearMap
  exact ⟨MonoidHom.toAdditive.symm q.toAddMonoidHom,fun x => hq (Additive.ofMul x)⟩

end OAI.RepresentationTheory.Langlands.SCusp
