module

public import OAI.NumberTheory.Transcendence.Geo.Betti.Basic
public import OAI.NumberTheory.Transcendence.Geo.Cx.Ops
import Mathlib.Topology.ContinuousMap.Sigma

/-! Cohomology of disjoint unions. -/

@[expose] public section
noncomputable section

open Function

namespace OAI.NumberTheory.Transcendence

theorem Cx.pi.bijective_H {ι : Type*} {Y : Cx} {X : ι → Cx}
    (f : ∀ i, Y ⟶ₖ X i)
    (hf : ∀ n, Bijective (fun x i => (f i).f n x)) (n : ℤ) :
    Bijective (fun x i => (f i).H n x) := by
  have e : (fun x i => (f i).H n x) = HEquiv X n ∘ (lift f).H n :=
    funext fun x => funext fun i => (π_lift_H f x i).symm
  rw [e]
  exact (HEquiv X n).bijective.comp ((lift f).qiso_of_bijective hf n)

namespace Betti

variable {ι : Type*} {Y : Type} [TopologicalSpace Y]
    {X : ι → Type} [∀ i, TopologicalSpace (X i)]

theorem bijective_postcomp_of_sigma (f : ∀ i, C(X i, Y))
    (hf : IsHomeomorph (fun x : Sigma X => f x.1 x.2)) (n : ℕ) :
    Bijective (fun s : Σ i, C(simplex n, X i) => (f s.1).comp s.2) :=
  let e := ContinuousMap.sigmaCodHomeomorph (simplex n) X
  let g := Homeomorph.arrowCongr (Homeomorph.refl (simplex n))
    (hf.homeomorph _)
  g.bijective.comp e.symm.bijective

theorem bijective_pull_of_sigma (A : Type) [AddCommGroup A] (f : ∀ i, C(X i, Y))
    (hf : IsHomeomorph (fun x : Sigma X => f x.1 x.2)) (n : ℤ) :
    Bijective (fun x i => (pull A (f i)).f n x) := by
  cases n with
  | negSucc =>
    exact ⟨fun _ _ _ => Subsingleton.elim ..,
      fun _ => ⟨0, funext fun _ => Subsingleton.elim ..⟩⟩
  | ofNat n =>
    let e := Equiv.ofBijective _ (bijective_postcomp_of_sigma f hf n)
    let h := Equiv.piCurry (fun i (_ : C(simplex n, X i)) => A)
    exact h.bijective.comp (e.arrowCongr (Equiv.refl A)).symm.bijective

theorem bijective_pull_H_of_sigma (A : Type) [AddCommGroup A] (f : ∀ i, C(X i, Y))
    (hf : IsHomeomorph (fun x : Sigma X => f x.1 x.2)) (n : ℤ) :
    Bijective (fun x i => (pull A (f i)).H n x) :=
  Cx.pi.bijective_H _ (bijective_pull_of_sigma A f hf) n

end Betti
end OAI.NumberTheory.Transcendence
