module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.FrameEff
public import OAI.NumberTheory.Transcendence.Geo.SA.BettiScheme

/-! # Enumerating frames -/

public section

open AlgebraicGeometry Module
namespace OAI.NumberTheory.Transcendence.Effective

class FrameEnum : Prop where
  can : Can (EDRFIELD K, ECELL K X, ALL s : K →+* ℂ,
    (INPUT a, exactC (s a)) ⟶ₑ INPUT i, EFIN n, enumerate (X.Frames s i n))

attribute [effect] FrameEnum.can

theorem FrameEnum.assemblyStep [EDR] [AnSA] [FullMapAPI] [FreeAbAPI] [BettiCompute] :
    FrameEnum where
  can := by
    eff_intro' K X s i n
    eff_enum fun bd : (Basis n ℚ (X.HB (Sp.pt s) ℚ i)) × (Basis n K (X.HD i)) =>
      (⟨bd.1, bd.2⟩ : X.Frames s i n)
    · exact fun f => ⟨(f.b,f.d),rfl⟩
    · eff
    · eff

end OAI.NumberTheory.Transcendence.Effective
