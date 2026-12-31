module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Large.Upgrade
public import OAI.NumberTheory.Langlands.FundamentalCurve.GameLevelAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Unique
import OAI.NumberTheory.Langlands.FundamentalCurve.Large.Universal
import OAI.NumberTheory.Langlands.FundamentalCurve.Large.Simple
import OAI.NumberTheory.Langlands.FundamentalCurve.Large.HasNet.Chart
import OAI.NumberTheory.Langlands.FundamentalCurve.Large.Stage
import OAI.NumberTheory.Langlands.FundamentalCurve.Large.HasNet.Deck
import OAI.NumberTheory.Langlands.FundamentalCurve.Tube

/-!
# Apply covering supplement to curves at full level
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Large

open Sites Context

private theorem consequences {k : Type} [CommRing k] {D : Display k} [IsSite D]
    (net : HasNet D) (h : SimpleSite D) : Consequences D where
  constant := constant h
  trivial := trivial_metric net h
  compact := trivial_compact net h
  quotient {K} _ S _ _ _ _ _ := by
    let : TopologicalSpace K := ⊥
    exact classifies (net.quot S) (S.universal h)

theorem upgrade_of [HaveGame] (s : HaveUnarySimple) (t : HaveOverSimple)
    {B : Base} [B.Valid] [B.R.NeutralTensor]
    (T : Tower B) [T.Valid] [SecondCountableTopology T.K] : Upgrade T := by
  let g := (Tower.Level.full (T := T)).game
  have full : T.commonCurve.FullAt (free _ 1) :=
    g.good_close true (fun _ _ => @Subsingleton.elim (Fin 1) _ _ _)
  have x : HasNet (g.stack (free _ 1)) := HasNet.chart _
  have y := HasNet.stage _ full x
  have ta : TubeAnchor T.commonCurve (free _ 1) := Game.Tubing.cogen g
  exact {
    stack := consequences x (s B T)
    unseparated := consequences y (T.commonCurve.simple_y full (s B T))
    separated := consequences (HasNet.separate _ ta y) (t B T) }

end OAI.NumberTheory.Langlands.FundamentalCurve.Large
