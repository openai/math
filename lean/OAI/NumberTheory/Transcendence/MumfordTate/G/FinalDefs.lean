module

public import OAI.NumberTheory.Transcendence.MumfordTate.G.ResultsDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.G.ConcreteDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.G.HeightDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.F.Class
public import OAI.NumberTheory.Transcendence.MumfordTate.F.GoodEtale

/-!
# The comparison conclusion

All parts of theorem G and related introduction statements
in the prescribed geometric class, incl. (v), (vi).
To be proved on actual geometric systems; see also applicability
statements for cells (including pairs) and their conjugates.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.G

structure Final (geo : GeoPred) (t : Sys ⊥ Unit) : Prop
    extends RealGeo geo t, Inputs geo t pPhi, Results geo t where
  height : HeightAll geo
  goodEtale : AllSys geo (fun _ _ _ _ _ X => X.GoodEtale)
  classes : FrobeniusClassesAll geo pPhi

lemma Results.comparisonAll {geo t} (h : Results geo t) : ComparisonAll geo :=
  fun X hx => (h.comparison X hx).toComparison

end OAI.NumberTheory.Transcendence.MumfordTate.G
