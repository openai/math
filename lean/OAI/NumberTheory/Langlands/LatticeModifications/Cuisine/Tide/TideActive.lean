module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Switch
public import OAI.NumberTheory.Langlands.LatticeModifications.TideCross
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Strait
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Renew

/-!
# Two-slot (respectively unary) chamber predicates on an era recipe

* `Kept`: renewal for dry flights on left, on right, and joint (station
  for *renewal* is always joint).
* `Active`: Live+Kept+Switching.
* `Hot`: Live+Async.
* `Signed`: low Active; high Async and backed at buoys.

No primed/ready or sound premise built in. In particular the predicates
do not mention buttons, trial order fee, issuer, or other nonunique data.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide

open PIT Supply Emission Filter
open scoped Ac

open Stereo
variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K]
variable {I : Type} {S : Theme I} {x : Years K S}
variable {U : UFrame I}
variable {Z : Type} [GeneralizedBooleanAlgebra Z]

section

variable {t : Twin} (σ τ : Strait t) (m : S.Records)
local notation "st" => m.station U t.face
local notation "v" => x.viewer m

structure Kept (r : Recipe U (x.lamp m) Z) : Prop where
  left : r.Lasts st v σ.Wide (dry (m.station U t.fx) v)
  right : r.Lasts st v σ.Wide (dry (m.station U t.fy) v)
  both : r.Lasts st v σ.Wide (dry st v)

structure Active (r : Recipe U (x.lamp m) Z) : Prop where
  live : Live st r σ.Wide
  kept : Kept σ m r
  switching : Switching st t r σ.Wide

structure Hot (r : Recipe U (x.lamp m) Z) : Prop where
  live : Live st r σ.Wide
  wavy : Async st t r σ.Wide

structure Signed (ink : Inlay (x.harbor U t.face m) Z)
    (r : Recipe U (x.lamp m) Z) : Prop where
  covers : σ.Covers τ
  active : Active σ m r
  wavy : Async st t r τ.Wide
  backs : Backs τ.Wide ink r

end
section

variable {F : Face} (σ : Bay F) (m : S.Records)
local notation "st" => m.station U F
local notation "v" => x.viewer m

abbrev UKept (r : Recipe U (x.lamp m) Z) :=
  r.Lasts st v σ.Wide (dry st v)

structure UHot (r : Recipe U (x.lamp m) Z) : Prop where
  live : Live st r σ.Wide
  wavy : UAsync st r σ.Wide

structure ULit (r : Recipe U (x.lamp m) Z) : Prop where
  live : Live st r σ.Wide
  kept : UKept σ m r
  wavy : UAsync st r σ.Wide

end

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide
