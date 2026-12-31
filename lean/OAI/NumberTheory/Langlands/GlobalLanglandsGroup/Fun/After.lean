module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.Transport.Base

/-! Further BC compatibilities after P6 fun:adjunction. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun

open Isobar Param

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]


structure After (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] : Prop where
  bc_id (A : Isobar F) : A.bc (.id F) = A
  compat (f : F →+* E) : BCCompat f
  usual (e : F ≃+* E) : Transport.Usual e
  galois [Algebra F E] [IsGalois F E] : Galois F E

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasCoeff K]

theorem after [HasFlath] [HasNonarchAdmissibility] [LocalReciprocityGL]
    (h : TransferCoeff K) (t : Transfer) : After F E where
  bc_id := h.bc_id
  compat := h.bcCompat t
  usual e := Transport.usual e h t
  galois := galois F E h t fun σ D hc ↦ by
    obtain ⟨p,rfl⟩ := hc
    rw [Transport.usual σ h t _, Multiset.map_singleton]
    exact cuspidal_singleton _

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun
