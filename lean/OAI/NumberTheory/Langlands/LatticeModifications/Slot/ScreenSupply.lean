module

public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Screen
public import OAI.NumberTheory.Langlands.Digit.ShellAPI
public import OAI.NumberTheory.Langlands.Fr.FramedAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Height
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Family
import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Solo
import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Duet
import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Ensemble
import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Ready

/-!
# Slot transfer from blade
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Slot

open FieldSetup Rates Cyc
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}
  [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K} {s : Screen R p}
  [PotentialLaw p.val] [Fr.API p] [Digit.ShellAPI]

universe u

theorem supply_screen (ok : S.OkLie) (hk : l.Kinematics) (law : l.FamilyLaw)
    (height : l.HeightLaws) (blade : Screen.Blades.{u} s) :
    Supply.{u} (roster s) l a := by
  constructor
  · intro I U L l n ε hp
    filter_upwards [l.ready ok hk height n,blade l.fast (half_pos hp)] with i hl b
    apply UnaryOK.of
    intro _ _ _ _ _ _ _ _ _ _ _ hd
    exact solo hk law hl (fun h => b h) hd
  · intro I U L M l m n ε hp
    filter_upwards [l.ready ok hk height n,m.ready ok hk height n,
      blade (l.fast.sum m.fast) (half_pos hp)] with i hl hm b
    apply BinaryOK.of
    intro _ _ _ _ _ _ _ _ _ _ _ hd
    exact duet hk law hl hm (fun h => b h) hd

end OAI.NumberTheory.Langlands.LatticeModifications.Slot
