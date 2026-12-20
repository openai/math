/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.Legal

/-!
# Legal selection: flattened index
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.NSA
set_option synthInstance.maxSize 4096

universe u v w

/-- Selection on an internal dependent pair index.
Specify the desired pointwise property `P`; to select values legally
it suffices to know how to select legally after reindexing on a single
internal index. E.g., one can use this to lift representative arrays. -/
theorem select2 {I : Obj.{u}} [Testable I] {J : I → Obj.{v}}
    [∀ i, Testable (J i)] {α : ∀ i, J i → Type w} {S : Space} [∀ i j, Law (α i j) S]
    (hJ : Legal J) (P : ∀ i j, α i j → Prop)
    (select : ∀ (K : Obj.{max u v}) [Testable K] (i : K → I), Legal i →
      ∀ j : ∀ k, J (i k), Legal j →
      ∃ z : ∀ k, α (i k) (j k), Legal z ∧ ∀ k, P (i k) (j k) (z k)) :
    ∃ t : ∀ i j, α i j, Legal t ∧ ∀ i j, P i j (t i j) := by
  obtain ⟨J,rfl⟩ := hJ.internal
  obtain ⟨z,hz,h⟩ := select (ISigma J) ISigma.fst (by legal) ISigma.snd (by legal)
  let Goal (r : ∀ i : I, J i → Σ j, Obj.El (J j)) :=
    ∃ t : ∀ i j, α (r i j).1 (r i j).2,
      Legal t ∧ ∀ i j, P (r i j).1 (r i j).2 (t i j)
  let r (i : I) (j : J i) : Σ i, Obj.El (J i) :=
    ⟨ISigma.fst (ISigma.mk i j), ISigma.snd (ISigma.mk i j)⟩
  have g : Goal r := ⟨fun i j => z (ISigma.mk i j),by legal,fun _ _ => h _⟩
  have e : r = fun i j => ⟨i,j⟩ := by
    funext i j
    exact ISigma.mk_inj (ISigma.eta _)
  rw [e] at g
  exact g

end OAI.NumberTheory.RankCircuits.NSA
