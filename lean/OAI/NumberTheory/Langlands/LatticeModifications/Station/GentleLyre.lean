module

public import OAI.NumberTheory.Langlands.LatticeModifications.GentleAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Station.GentleContact
public import OAI.NumberTheory.Langlands.LatticeModifications.Lyre

/-! Finite-width contact by Lyre. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Station

open CategoryTheory.Langlands

open Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {I : Type} {U : UFrame I} {r : Station I l y} {A : Badges}
    [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K}
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C] {D : Vox R p C} {f : Fleet R p}

public theorem gentle_of_lyre [HaveTrajectory] [HaveLocale] [SoftWarpAPI] [FeedbackKit]
    (lyre : f.Lyre.{0} l) (rig : f.Rigorous) (has : f.has D) (q : Gears) (valid : r.Valid U A) :
    r.Gentle U A (r.capsule (C := fun _ => C) (fun _ => D) q ⊤ A) := by
  intro n δ hδ
  obtain ⟨κ, W, hw, req⟩ := contact rig has valid n
  refine ⟨κ, W, hw, ?_⟩
  filter_upwards [req, lyre valid hδ] with i req ly
  intro H hH a b ha hb w lab dep small
  have hp : 0 < H := by positivity
  have uni : r.Unison A i D a b H := fun d j =>
    ⟨_, le_refl _, req H hp a b ha hb w lab dep small d j⟩
  have bd := ly has hp uni ⊤
  rw [quota_eq, ← mul_assoc, mul_comm _ δ] at bd
  exact bd

end OAI.NumberTheory.Langlands.LatticeModifications.Station
