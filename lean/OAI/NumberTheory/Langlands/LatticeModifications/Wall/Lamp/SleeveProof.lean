module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.SleeveTurn
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.SleeveWall
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.FacesPull
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.GlowAPI
public import OAI.NumberTheory.Langlands.AG.VDivNear
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.Lenses

/-!
# Sleeves across rotation and exchange
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace Lamp
open _root_.CategoryTheory AG Space Ordnance Mint Portico

theorem sleeveTurn (R : Roster) [ReelBase R] [Subsingleton R.I]
    [ChowBM R.k] [Biv (Space R.k)] [ReelLegend R]
    [ReelTurn R] [EAPI R.k]
    [GlowAPI R] [ScanAPI R] [PlateauAPI R] [BlinkLaw R] [VNearAPI R.k]
    [SmithAPI R] [Counter.TunnelAPI R.toGround]
    (plain : ∀ (S : Shape R) l, (Layer.plain S l).Valid) :
    SleeveTurn R where
  turn := by
    intro S q a a' r lo i u v h le
    apply (ReelTurn.turn_palm r lo h le).mono
    intro p lift hi A B b b' floor σ τ _ d e g raw U src P hold pin hear doors payload
    obtain ⟨G,view,anchor⟩ := atHome hi i e b (plain ..) floor
    have cargo : r.Payload (hi.grounded i (G.high P)) (G.right P) :=
      (payload.pre (G.belt P)).congr (G.left P).arr rfl
    obtain ⟨palm,equ⟩ := lift hi _ _ (G.strict_high P) _ cargo
    let c := Glass.roof palm
    have run := Glass.digs palm b b' raw hold (b.root _ (plain ..)).1.toValid
      pin hear doors (fun _ => trivial) anchor
    rw [view] at run
    refine ⟨c,run,?_⟩
    intro n x
    apply c.pull_ext
    rw [c.pull_spec,map_smul]
    refine (equ n x).trans ?_
    apply congrArg
    rw [Glass.high,EAPI.pull_trans,view,EAPI.pull_refl]
    rfl

theorem sleeveWall (R : Roster) [ReelBase R] [Subsingleton R.I]
    [ChowBM R.k] [Biv (Space R.k)] [ReelLegend R]
    [Crossing R.p R.k R.n R.E] [ChowCharge R.k]
    [ReelFace R] [EAPI R.k]
    [BMLaws (Space R.k)] [CycleAPI R.k]
    [GradeLaw (Space R.k)] [HomogeneousSeeds (Space R.k)]
    [ChargeAPI R.k] [WK.StackAPI R.k]
    [GlowAPI R] [ScanAPI R] [PlateauAPI R] [BlinkLaw R] [VNearAPI R.k]
    [SmithAPI R] [Counter.TunnelAPI R.toGround] :
    SleeveWall R where
  wall := by
    intro S q p a r lo hi i t h et em A B b b' σ τ _ d E H send hv D
      g raw k le mi pol ls U src P hold pin hear doors payload
    let G := windowGlass hi i H k
    have stamp : (bead D P).pull (G.belt P) =
        (D.seam hi i k Unit).pull (G.slit P).map := by
      rw [← seam hi i H k D]
      exact pull_stamp_congr (spooled D k) (a := (G.belt P).trans P.roof.forget)
        (b := (G.slit P).map.trans G.map)
        (G.belt_square P).obj.symm (G.belt_square P).arr.symm
    have cargo : r.Payload h (hi.grounded i (G.high P)) (G.right P)
        ((D.seam hi i k Unit).pull (G.slit P).map) := by
      rw [← stamp]
      exact (payload.pre (G.belt P)).congr (G.left P).arr rfl (.refl _)
    obtain ⟨palm,equ⟩ := ReelFace.face_palm r lo hi h et em _ _ (G.strict_high P) _ cargo
    let c := Glass.roof palm
    refine ⟨c,Glass.digs palm b b' raw hold pol.toValid pin hear doors (over_ok send mi)
      (upstairs hi i H k E b hv pol ls le), ?_⟩
    intro e x n
    apply (Node.faces_pull_iff c.strict_forget (.refl _) _ c.surj).mp
    · rw [c.pull_spec,← EAPI.pull_trans]
      exact equ e x n
    exact GD.ff_restrict _ _
end Lamp
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
