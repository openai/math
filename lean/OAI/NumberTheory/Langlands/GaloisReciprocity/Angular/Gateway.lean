module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Frame
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Armed
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Sky.Tiny
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Sky.BasicEnergy
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Excess
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.Pad

/-!
# Angular synthesis: gateway interface

From geometric CM paint to cheap markers in two formats.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular

open Filter Tiles

/-- Surface requirements of angular synthesis. -/
structure Ready {K : Sky} {S : Static} (m : ℕ) (F : Surface K S) (C : Climate S) : Prop where
  energy : K.BasicEnergy
  tiny : K.Tiny m
  sound : F.Sound
  excess : F.Excess
  pad : F.Pad
  climate : C.Valid

class Gateway : Prop where
  tiles (M : Mission) (d m : ℕ) (hm : 10^30 ≤ m)
      (hd : 0 < d) (hd' : d ≤ m) (hr : M.r ≤ m) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ T : ℝ in atTop,
      ∀ L : Stage M, Ready m L.F L.C → (∀ p, M.good p → L.K.good p) →
        (Frame.tiles L d m T).Good L.F L.C →
        L.DeepKit k T ∧ L.PackKit k T
  arm (d r m : ℕ) (hm : 10^30 ≤ m)
      (hd : 0 < d) (hd' : d ≤ m) (hr : r ≤ m) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ T : ℝ in atTop,
      ∀ {K : Sky} {S : Static} (F : Surface K S) (C : Climate S)
        (α β : K.Z → Fin r → ℝ), Ready m F C →
        ∀ (f : Bool → Frame ⟨d, r, m, 4*T⟩ K),
          (f false).ribbon.carrier = (f true).ribbon.carrierᶜ →
          (∀ i, (f i).Aims α β) → (∀ i, (f i).Good F C) →
          Armed F C α β k T

end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
