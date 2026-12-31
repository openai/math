module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Patch
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Pi
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.ThermalAPI

/-!
# API specification: short comparisons

Paper 4 `comp:patch`, `comp:uniform`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN

structure PatchLaws (K : ℕ) : Prop where
  single {ι B : Type} [Fintype ι] [AddCommGroup B] [Subsingleton B]
    {M : Lab finiteKit} {D : ALab finiteKit}
    {m : Msg ι B M} {J : Mark ι B D}
    {R S L ε : ℝ} (acc : Accuracy K L ε) (size : S ≤ L)
    (patch : Patch m J R S ε)
    {H : Geo finiteKit} {w : ℝ} (good : Good H w)
    {T : ℝ} {x : State H D.lab} (caps : Caps D x 0 T) :
    cost m J T x ≤ L⁻¹ * T * w ∧
    ∀ {s : Smooth ι M}, m.smooth = some s → ∀ j : ℤ, |s.scale.step j| ≤ 1 →
      (speed H w s.scale * |s.scale.step j| -
        2 * thermalC * (s.scale.d.val * s.scale.step j)^2 - L⁻¹) * T * √w ≤
      dist (compress m J T x) (compress (m.step s j) J T x)

def patchK : ℕ := Classical.epsilon PatchLaws

class PatchAPI : Prop where
  laws : PatchLaws patchK

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
