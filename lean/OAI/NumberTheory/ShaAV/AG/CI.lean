module

public import OAI.NumberTheory.ShaAV.AG.CI.Count
import OAI.NumberTheory.ShaAV.AG.CI.Regularity
import OAI.NumberTheory.ShaAV.Smooth.VelocityArc

namespace SAV.CI

public instance [NNData] [NNTheory] [SmoothKit] : Theory where
  bound := exists_bound
  card X := count X X.exists_regular_arc

end SAV.CI
