module

public import OAI.NumberTheory.Langlands.WD.MapBasic
import OAI.NumberTheory.Langlands.FRep.ScalarExact

/-!
# Exactness and faithfulness of extension of scalars
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD

open scoped TensorProduct

variable {k l m : Type} {G : Type} [Field k] [Field l] [Field m] [CharZero k]
  [CharZero l] [Group G] [TopologicalSpace G] [WeilDegree G]
  {X Y Z : WD k G}

open Function

section Algebra

variable (l) [Algebra k l]

theorem injective_toBaseChange (X : WD k G) : Injective (X.toBaseChange l) :=
  X.r.injective_toBaseChange l

theorem Hom.baseChange_injective : Injective (Hom.baseChange l (X := X) (Y := Y)) := by
  intro f g h
  ext x
  apply Y.injective_toBaseChange l
  rw [← Hom.baseChange_toBaseChange, ← Hom.baseChange_toBaseChange, h]

variable (f : X.Hom Y) (g : Y.Hom Z)

theorem Hom.injective_baseChange_iff : Injective (f.baseChange l) ↔ Injective f :=
  FRep.Hom.injective_baseChange_iff l f.r

theorem Hom.surjective_baseChange_iff : Surjective (f.baseChange l) ↔ Surjective f :=
  FRep.Hom.surjective_baseChange_iff l f.r

theorem Hom.exact_baseChange_iff :
    Exact (f.baseChange l) (g.baseChange l) ↔ Exact f g :=
  FRep.Hom.exact_baseChange_iff l f.r g.r

theorem shortExact_baseChange_iff :
    ShortExact (f.baseChange l) (g.baseChange l) ↔ ShortExact f g :=
  ⟨fun h => ⟨(f.injective_baseChange_iff l).mp h.injective,
    (g.surjective_baseChange_iff l).mp h.surjective, (f.exact_baseChange_iff l g).mp h.exact⟩,
   fun h => ⟨(f.injective_baseChange_iff l).mpr h.injective,
    (g.surjective_baseChange_iff l).mpr h.surjective, (f.exact_baseChange_iff l g).mpr h.exact⟩⟩

variable {f g} in
theorem ShortExact.baseChange (h : ShortExact f g) :
    ShortExact (f.baseChange l) (g.baseChange l) :=
  (shortExact_baseChange_iff ..).mpr h

theorem SES.baseChange :
    X.SES Y Z → (X.baseChange l).SES (Y.baseChange l) (Z.baseChange l)
  | ⟨_, _, h⟩ => ⟨_, _, h.baseChange l⟩

end Algebra

variable (σ : k →+* l)

theorem injective_toMap (X : WD k G) : Injective (X.toMap σ) :=
  letI := σ.toAlgebra
  injective_toBaseChange l X

theorem Hom.map_injective : Injective (Hom.map σ (X := X) (Y := Y)) :=
  letI := σ.toAlgebra
  Hom.baseChange_injective l

variable (f : X.Hom Y) (g : Y.Hom Z)

theorem Hom.injective_map_iff : Injective (f.map σ) ↔ Injective f :=
  letI := σ.toAlgebra
  Hom.injective_baseChange_iff l f

theorem Hom.surjective_map_iff : Surjective (f.map σ) ↔ Surjective f :=
  letI := σ.toAlgebra
  Hom.surjective_baseChange_iff l f

theorem Hom.exact_map_iff :
    Exact (f.map σ) (g.map σ) ↔ Exact f g :=
  letI := σ.toAlgebra
  Hom.exact_baseChange_iff l f g

theorem shortExact_map_iff :
    ShortExact (f.map σ) (g.map σ) ↔ ShortExact f g :=
  letI := σ.toAlgebra
  shortExact_baseChange_iff l f g

variable {f g} in
theorem ShortExact.map (h : ShortExact f g) :
    ShortExact (f.map σ) (g.map σ) :=
  letI := σ.toAlgebra
  ShortExact.baseChange l h

theorem SES.map :
    X.SES Y Z → (X.map σ).SES (Y.map σ) (Z.map σ) :=
  letI := σ.toAlgebra
  SES.baseChange l

end OAI.NumberTheory.Langlands.WD
