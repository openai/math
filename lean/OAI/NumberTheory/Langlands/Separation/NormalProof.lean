module

public import OAI.NumberTheory.Langlands.Separation.Normal
import OAI.NumberTheory.Langlands.Separation.FlagSky.SkyEnd

public theorem OAI.NumberTheory.Langlands.Separation.normalAPI : Separation.NormalAPI := by
  exact Separation.FlagSky.normalAPI Separation.FlagSky.solution
