module

public import OAI.Yamabe.Gauge.DiracRepresentation
public import OAI.Yamabe.Index.TrilinearSymbol

/-!
# Symbol of the circle-fixed operator

The symbol is the direct sum of the anti-self-dual and trilinear symbols.
-/

namespace OAI

@[expose] public section

namespace Yamabe.Index.ChargeFormula
open Gauge

/-- ASD plus trilinear; symbol for the circle-fixed block. -/
noncomputable abbrev fixedSymbol := asdSymbol.prod trilinearSymbol

end Yamabe.Index.ChargeFormula

end

end OAI
