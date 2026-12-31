module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.Sampling
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.Sound

/-!
# Sampling interface

To use the sampling theorem for arbitrary sound surfaces.
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Surface

class SamplingAPI : Prop where
  sampling {K : Sky} {S : Static} {F : Surface K S} (h : F.Sound) : F.Sampling

theorem Sound.sampling [SamplingAPI] {K : Sky} {S : Static} {F : Surface K S}
    (h : F.Sound) : F.Sampling :=
  SamplingAPI.sampling h

end OAI.NumberTheory.Langlands.GaloisReciprocity.Surface
