module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Vault.Solid
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Voice.Stamp

/-!
Arithmetic static stamps
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac
open ArithmeticIntersections Arith Spindle Tender Filter Topology
open Matrix

variable {I : Type} {U : UFrame I} [Serre.Available.{0}]
  {R : Arith} [R.Ambient]
  {G : Type} [Group G] [TopologicalSpace G]
  {D : R.wires.SubRightAct (TimeGroup G)}
  {M : ModeAlg} {L : Arc M (Clear U R)}

namespace Vault

variable (Q : Vault D L)
variable [OnClock D] [NozzleAPI] [U.CI]


variable [ChargeTensorAPI] [PriceTheorem] [SurfaceTheorem]

lemma residence : Q.voice.Resident where
  toRegulated := Q.regulated
  stamp c l := by
    obtain ⟨p,h,s,col,_⟩ := Q.sound.single (M.eye _) 1 0 one_pos
    let t := 1+M.a*c
    let w := max l (max 1 t)
    obtain ⟨x,e⟩ := Q.sound.prices p t w h ((le_max_right ..).trans (le_max_right ..))
      (one_pos.trans_le ((le_max_left ..).trans (le_max_right ..)))
    exact ⟨⟨x,p,h,col,w,Q.sale_of_prices p e,le_max_left ..,e.static s⟩⟩

end Vault
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
