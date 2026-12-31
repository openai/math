module
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Career.ReadsTatted.Token
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.StereoBeacon

/-!
# Palette locality by replay
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Storm
open Stereo

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {B : Backdrop} {g : Foundry B S} [GenericKit.{0}] [VelocityKit.{0}]
    {s : g.Shop}
variable {I : Type} {U : UFrame I} {X : I → WireSys B.N}

def Echo (K : Career s U X) (M N : Meeting S X) (wide : PIT.Qty → Prop) : Prop :=
  ∀ t, K.Covers wide t → ∀ Ω p, K.Reads M t Ω p → K.Reads N t Ω p

/-- Barrier between static storms and the replay proofs in Stereo.
Only needed to transport exact receipts between configurations
that agree on palette. -/
structure Prism (s : g.Shop) : Prop where
  replay {I : Type} {U : UFrame I} [U.CI] {X : I → WireSys B.N}
    {K : Career s U X} {M : Meeting S X} {wide μ ν r} :
    K.Audited M wide μ → K.Audited (M.next r) wide ν →
    Encore K.f U M.run r →
    Echo K M (M.next r) wide

variable {K : Career s U X} {M N M' N' : Meeting S X} {wide : PIT.Qty → Prop}

lemma echo_tat (e : Echo K M M' wide) (x : M'.b.x = M.b.x) (z : M'.b.z = M.b.z)
    (h : K.ReadsTatted M wide) :
    K.ReadsTatted M' wide := by
  intro t w Ω
  obtain ⟨p,r,tat⟩ := h t w Ω
  exact ⟨p,e t w Ω p r,by rw [x,z]; exact tat⟩

lemma echo_coupled (e : Echo K M M' wide) (f : Echo K N N' wide) (h : K.Coupled M N wide) :
    K.Coupled M' N' wide := by
  intro t w Ω
  obtain ⟨p,r,s⟩ := h t w Ω
  exact ⟨p,e t w Ω p r,f t w Ω p s⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Storm
