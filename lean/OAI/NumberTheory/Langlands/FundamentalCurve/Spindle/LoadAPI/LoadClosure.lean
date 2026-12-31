module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.LoadAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Album.Load
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.EntangleAPI.Seal

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

theorem LoadAPI.closure : LoadAPI := by
  exact @Album.loader Entangle.EntangleAPI.closure

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
