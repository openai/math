module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Ready
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Switch
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Strait
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Pair
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Honest
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Bounty

/-!
# Bare renewal contract

* Bountiful on axis: honest reading, at all normal pins.
* Bids on axis + (hardy) switch law: full renewal on axis.
* Pair: also a joint policy.
  Under switch law, full joint renewal follows from axis bids.
  Without, axis bounty yields joint honesty at *final* stamps.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

open PIT Supply Stereo Emission Tide

variable {K : Ac.{0}} [Tensor K]
variable {I : Type} {T : Theme I} {x : Years K T}
variable {U : UFrame I} {m : T.Records} {F G H : Face}
variable [Serre.Available.{0}] {Z : Type} [GeneralizedBooleanAlgebra Z]

namespace BarePlan

section

variable (m)
variable (H : Face) (wide : Qty → Prop) (r : Recipe U (x.lamp m) Z) (F : Face)

abbrev Bounty :=
  Recipe.Bountiful (m.station U H) (x.viewer m) r wide (m.station U F)

abbrev Bids :=
  Wage.Bids (m.station U H) (x.viewer m) (r.wage wide)
    (dry (m.station U F) (x.viewer m))

abbrev Lasts :=
  Recipe.Lasts (m.station U H) (x.viewer m) r wide
    (dry (m.station U F) (x.viewer m))

abbrev Reads (a : Watch (x.machine m)) :=
  Wage.Honest (x.viewer m) (r.wage wide) a (fun _ => 0) (x.edict m U F)

end

variable (m)

structure Single (σ : Bay F) (r : Recipe U (x.lamp m) Z) : Prop where
  lasts : Switch (m.station U F) r σ.Wide True (Swarm (m.station U F)) →
    Bids m F σ.Wide r F → Lasts m F σ.Wide r F
  reads : Bounty m F σ.Wide r F →
    ∀ {t}, Stamp.Normal t (m.station U F) → Reads m σ.Wide r F .full t

structure Side (H : Face) (wide : Qty → Prop) (r : Recipe U (x.lamp m) Z)
    (F : Face) (q : Bay G) (switch : Prop) : Prop where
  lasts : switch → Bids m H wide r F → Lasts m H wide r F
  reads {y a v n c l t}
    {g : (m.station U F).Fork (m.station U G) (m.station U H)} :
    Bounty m H wide r F →
    Stamp.Normal t (m.station U F) →
    q.Wide y → Swell (x.machine m) (m.station U G) y a v n c →
    g.Sync t.mark n l →
    ∀ d, Reads m wide r F (.pair d y a) t

structure Pair {u : Twin} (σ : Strait u) (r : Recipe U (x.lamp m) Z) : Prop where
  left : Side m u.face σ.Wide r u.fx σ.right
    (Switching (m.station U u.face) u r σ.Wide)
  right : Side m u.face σ.Wide r u.fy σ.left
    (Switching (m.station U u.face) u r σ.Wide)
  lasts : Switching (m.station U u.face) u r σ.Wide →
    Bids m u.face σ.Wide r u.fx → Bids m u.face σ.Wide r u.fy →
    Lasts m u.face σ.Wide r u.face
  reads : Bounty m u.face σ.Wide r u.face →
    ∀ {t}, Stamp.Normal t (m.station U u.face) → Reads m σ.Wide r u.face .full t
  reads_final : Bounty m u.face σ.Wide r u.fx → Bounty m u.face σ.Wide r u.fy →
    ∀ {t}, Stamp.Final t (m.station U u.face) → Reads m σ.Wide r u.face .full t

end BarePlan

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

open PIT Supply Stereo Emission Tide

class Bonanza [Serre.Available.{0}] : Prop where
  single {K : Ac.{0}} [Tensor K] {I : Type} {T : Theme I} {x : Years K T}
    {U : UFrame I} {p : x.Buttons} {s : ℕ → ℕ} {m : T.Records}
    {Z : Type} [GeneralizedBooleanAlgebra Z] {r : Recipe U (x.lamp m) Z}
    {F : Face} {σ : Bay F} :
    Primed U p s F m → σ.Sound → Live (m.station U F) r σ.Wide → BarePlan.Single m σ r
  pair {K : Ac.{0}} [Tensor K] {I : Type} {T : Theme I} {x : Years K T}
    {U : UFrame I} {p : x.Buttons} {s : ℕ → ℕ} {m : T.Records}
    {Z : Type} [GeneralizedBooleanAlgebra Z] {r : Recipe U (x.lamp m) Z}
    {u : Twin} {σ : Strait u} :
    Tide.Ready U p s u m → σ.Sound → Live (m.station U u.face) r σ.Wide → BarePlan.Pair m σ r

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
