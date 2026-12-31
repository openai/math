module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Claim
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Primed.Reserve
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Duty

/-!
# Repricing at coupled appointments

If an appointment is earning at the high threshold, then even if we
got there transferring a recipe paid on some arbitrary rate card,
the same recipe earns it on the appointment's own terms. The common
invoice locks in normalized quotes anywhere we can place buoy
reserves (every white width). Only high fees asserted.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Storm

open ArithmeticShtukas
open Supply Emission PIT Stereo Choreo Cuisine Tide

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {B : Backdrop} {g : Foundry B S} {s : g.Shop}
  {I : Type} {U : UFrame I} {X : I → WireSys B.N}
  {K : Career s U X} {M : Meeting S X}
  {p : K.years.Buttons} {d : ℕ → ℕ} {t : Twin} {τ : Strait t} {μ μ' ν : Qty → ℝ} {r r' : Choreo.Score K}

lemma quote_eq (a : Claim K p d τ τ μ ν M r) (b : Claim K p d τ τ μ' ν M r')
    {q : Qty} (w : τ.Wide q) :
    Almanac.budget (μ q) = (Almanac.budget (μ' q) : Anchor.Plaque S → ℝ) := by
  obtain ⟨s,m,f⟩ := K
  have e : f = t.face := a.face
  subst f
  obtain ⟨_,h⟩ := a.ready.xy.geo.stores
  obtain ⟨z,rfl,_,v,f⟩ := h q w.1 _ zero_lt_one
  have l := a.good.earns w f
  rw (config := {transparency := .default}) [← funext (a.backs z v w), funext (b.backs z v w)] at l
  simpa only [one_mul] using revenue_rate l (b.good.earns w f)

lemma reprice (a : Claim K p d τ τ μ ν M r) (b : Claim K p d τ τ μ' ν M r') :
    Claim K p d τ τ μ' ν M r :=
  { a with
    good := {
      sends := a.good.sends
      earns := fun w s => by
        rw [← quote_eq a b w]
        exact a.good.earns w s }}

end OAI.NumberTheory.Langlands.LatticeModifications.Storm
