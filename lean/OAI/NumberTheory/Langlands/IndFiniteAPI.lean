module

public import OAI.NumberTheory.Langlands.Param.IndFinite.IndFiniteDefs
public import OAI.NumberTheory.Langlands.UpperRam.RamExtension
public import OAI.NumberTheory.Langlands.LocalWeil.LocalMap
public import OAI.NumberTheory.Langlands.LocalWeil.UpperRam

/-!
# Induction at a finite place is suitable for global Euler data induction
-/

public section

namespace OAI.NumberTheory.Langlands.LocalWeil

class IndFiniteAPI : Prop where
  indFinite_map :
    ∀ {K L : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
      [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
      (f : ClosureHom K L) (hf : Continuous f.base),
      Param.IndFinite K L (map f hf)

alias indFinite_map := IndFiniteAPI.indFinite_map

end OAI.NumberTheory.Langlands.LocalWeil

namespace OAI.NumberTheory.Langlands

class Param.ExtensionAPI : Prop where
  indFinite :
    ∀ {K L : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
      [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
      {W : Type} [Group W] [TopologicalSpace W] [WeilDegree W] [UpperRam W]
      {W' : Type} [Group W'] [TopologicalSpace W'] [WeilDegree W'] [UpperRam W']
      {i : W' →ₜ* W} {g : ℝ ≃o ℝ},
      UpperRam.Extension i g (ramIndex K L) (diffExp K L) →
      ∀ (f : K →+* L), Continuous f →
        WeilDegree.q W = resCard K → WeilDegree.q W' = resCard L →
        Param.IndFinite K L i

alias UpperRam.Extension.indFinite := Param.ExtensionAPI.indFinite

end OAI.NumberTheory.Langlands
