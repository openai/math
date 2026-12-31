module

public import OAI.NumberTheory.Langlands.PlacesRestrict

/-! Abbreviations for fibers. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

namespace Place

variable (v : Place K) (f : K →+* L)

abbrev Fiber := {w : Place L // w.restrict f = v}

abbrev Above (L : Type) [Field L] [NumberField L] [Algebra K L] := v.Fiber (algebraMap K L)

instance (w : v.Fiber f) : Fact (w.1.restrict f = v) := ⟨w.property⟩

instance : Nonempty (v.Fiber f) :=
  (restrict_surjective f v).elim (fun w hw => ⟨⟨w, hw⟩⟩)

end Place

namespace FinPlace

variable (v : FinPlace K) (f : K →+* L)

abbrev Fiber := {w : FinPlace L // w.restrict f = v}

abbrev Above (L : Type) [Field L] [NumberField L] [Algebra K L] := v.Fiber (algebraMap K L)

instance (w : v.Fiber f) : Fact (w.1.restrict f = v) := ⟨w.property⟩

instance : Nonempty (v.Fiber f) :=
  (restrict_surjective f v).elim (fun w hw => ⟨⟨w, hw⟩⟩)

end FinPlace

end OAI.NumberTheory.Langlands
