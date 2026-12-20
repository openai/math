/- Changed for OAI.NumberTheory.EllipticRank: station refactoring. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Boot
public import OAI.NumberTheory.RankCircuits.NSA.Named
public meta import OAI.Internal.ProofLocalInstance

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

/-- Standardize at station z.
Names shadows fld:StationField, kit, L, T, n, hn (>0), K0 (hK ≥1),
Local instances.
-/
scoped syntax &"zstd " term:max (" with" (ppSpace colGt ident)+)? : tactic

open Lean in
macro_rules
| `(tactic| zstd $z $[with $hs:ident*]?) => do
    let i := mkIdent ∘ Name.mkSimple
    `(tactic|
      (std_named [$(i "fld") := ($z).k, $(i "kit") := ($z).kit,
        $(i "L") := ($z).L,
        $(i "T") := ($z).T, $(i "n") := ($z).n, $(i "hn") := ($z).n_pos,
        $(i "K0") := ($z).K0, $(i "hK") := ($z).bound_K0.1,
        hx := ($z).complex,
        hf := ($z).finite, he := ($z).nonempty] $[with $hs*]?
       proof_local_instance := hx
       proof_local_instance := hf
       proof_local_instance := Fintype.ofFinite $(i "L")
       proof_local_instance := he))

end OAI.NumberTheory.RankCircuits.Square
