module

public import OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Table.Screen.Deposit
public import OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Polar
import OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Bins
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.FanMap.Tailor

/-! # Dues to corridor -/

@[expose] public section

noncomputable section
open Set

namespace OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Table.Screen

open scoped Ac
open DG Emission Exchange Borealis Pair
open Supply PIT Stereo Pair.Illum
variable [HaveLocale] [ArcticLaw] [TundraLaw]

section
variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p₀ : Nat.Primes} {l : S.Scope p₀} {g : Rise l Unit}
  {I : Type} {U : UFrame I} {f : Starlight}
  [Serre.Available.{0}] [Db.Law]
  {T : Table g f U} {H : T.Sky} {e : Spool f U}

open Euler
variable (C : Screen H e)

theorem thaw {Ω : Worth.Mask S} {r : Offset S.n K → ℂ}
    (fc : H.Forecast C.y C.ψ C.a Ω r)
    (a : C.a ≠ 0)
    (degree : ∃ n, ∀ Z, (C.game.χ Z).totalDegree ≤ n)
    (normal : NormalSymbol C.game.i C.game.axis C.game.m C.game.a C.game.symbol) :
    Corridor C.game.batch Ω T.rates.κ (C.φ ∘ r) := by
  obtain ⟨J,D,v,k,s,t⟩ := ArcticLaw.outlook C.watch
  refine synchronize (p := H.x.v) l fc.area (C.φ.continuous.comp_continuousOn fc.cts)
    v k s ?_ a degree normal
  intro δ hδ
  obtain ⟨ε,hε,h⟩ := t δ hδ
  refine ⟨ε/2,half_pos hε,?_⟩
  intro b g w hg robust gap slides
  obtain ⟨z,val,dep⟩ := C.deposited fc a g hg w robust b slides
  have small : w.mass ≤ H.x.v.mass := robust.self_of_nhds.le l
  have near : |2*w.mass-H.x.v.mass-H.x.v.mass| ≤ ε :=
    abs_le.mpr ⟨by linarith only [gap],by linarith only [small,hε]⟩
  obtain ⟨c,bin,err⟩ := h _ _ _ dep near
  exact ⟨c,z,bin,err,val⟩

end

theorem polar_of : Polar := by
  constructor
  · intro K _ _ S p l g I U f _ _ T H e u y ψ φ a symbol Ω r
      j h fc nz dg ns charge sponsor direct
    obtain ⟨x⟩ := h.x e
    exact thaw (Screen.mk h x u y
      _ φ _ symbol charge sponsor direct) fc nz dg ns
  · intro K _ _ S p l g I U f _ _ T H e y ψ φ h charge sponsor direct
    obtain ⟨x⟩ := h.x e
    obtain ⟨u⟩ := h.xp e
    exact (Screen.mk h x u y ψ φ 0 0 charge sponsor direct).bounded

end OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Table.Screen
