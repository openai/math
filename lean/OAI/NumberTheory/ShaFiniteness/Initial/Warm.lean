module
public import OAI.NumberTheory.ShaFiniteness.Initial.World
public import OAI.NumberTheory.ShaFiniteness.Initial.RiseCold

/-!
# Canonical hot choice
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Init.Tile
open Filter OAI.NumberTheory.RankCircuits NSA Growth HX OAI.NumberTheory.RankCircuits.Square

set_option synthInstance.maxSize 4096

variable {u : Port} {s : Stamp} (t : Tile u s)

def action : BAction u.d t.obj := u.rise t.cold

abbrev act := t.action.act

def warm (v : FinPlace u.d.K) (T : u.d.Bop) : (t.loc v).Hom (t.loc v) :=
  (t.can 0).hot (t.can 0) (t.act T) v

end OAI.NumberTheory.ShaFiniteness.Init.Tile
