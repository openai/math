module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Coffer
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Strike

/-! Mask locality in Wheel preliminary kernel. -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clerk

open PIT Supply LongBridge
open scoped Ac

section
variable {I : Type} {B : Machine I} {p : Lamps B} {U : UFrame I}
variable [Serre.Available.{0}] {A : Type} [Min A] {b : Batch B.N} {d : WheelDial U p}
variable {X : (wheel U p).world} (i : Mor X (wire U p b)) (v : Vault p)
    (M : BL (d.roll X)) (L : A → ℝ → ℝ → BL (d.roll X))

private def rect (Ω : A) : Chest A d b :=
  ⟨v, ⟨⟨X, ⟨M, fun K => L (Ω ⊓ K)⟩⟩, i⟩⟩

private lemma rect_K (j : ℚ) {Ω Ω' a a' : A} (h : Ω ⊓ a = Ω' ⊓ a') :
    (rect i v M L Ω).K0 j a = (rect i v M L Ω').K0 j a' :=
  congrArg (fun γ : A => Classical.epsilon fun S : Sb (v.cash U b) =>
    ∀ g : (v.ports b).Good U, (lamp U p).sub S =
      g.sq.push (i.push (d.get (Pane.slit M (L γ) j d.W)))) h
end

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l}
variable {I : Type} {M : Machine I} {L : Lamps M} (r : PIT.Station I)
variable [Serre.Available.{0}] (d : WheelDial r.U L)
  (readout : (s.Pair → ℝ) → Plate L)

lemma rain_of_inf (u : s.Pair → ℝ) (x : Qty) (b : Batch M.N) (j : ℚ)
    {Ω Ω' a a' : Worth.Mask S} (h : Ω ⊓ a = Ω' ⊓ a') :
    (coffer r d readout Ω u x b).K0 j a = (coffer r d readout Ω' u x b).K0 j a' := by
  let f := filmCut r d readout (pick r L x b).a
  exact rect_K (pick r L x b).icon (base r d readout u) (f u)
    (fun γ j t => f (u + Worth.link s γ j t)) j h

lemma rain (u : s.Pair → ℝ) (x : Qty) (b : Batch M.N) (j : ℚ)
    {Ω a : Worth.Mask S} (h : a ≤ Ω) :
    (coffer r d readout Ω u x b).K0 j a = (coffer r d readout a u x b).K0 j a :=
  rain_of_inf _ _ _ _ _ _ _ (by simp [h])

end OAI.NumberTheory.Langlands.LatticeModifications.Clerk
