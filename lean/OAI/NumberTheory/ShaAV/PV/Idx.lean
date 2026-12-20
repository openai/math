module
public import OAI.NumberTheory.ShaAV.PV.Product

/-! # Product coordinate index -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SAV.PV

variable (X Y : PV)

/-- The product coordinate index equivalence.
Prefer to a bare application of `toLex` to a pair: depending on expected type,
Lean can infer an extra (definitionally harmless but inconvenient) layer
of `Lex`, e.g. as in `prod_coord`. -/
def pidx : X.ι × Y.ι ≃ (X.prod Y).ι := toLex (α := X.ι × Y.ι)

theorem coord_pidx (z : X × Y) (i : X.ι) (j : Y.ι) :
    (X.prod Y).coord z (X.pidx Y (i,j)) = X.coord z.1 i * Y.coord z.2 j := rfl

theorem lead_pidx (z : X × Y) :
    (X.prod Y).lead z = X.pidx Y (X.lead z.1, Y.lead z.2) :=
  X.prod_lead Y z

end SAV.PV
