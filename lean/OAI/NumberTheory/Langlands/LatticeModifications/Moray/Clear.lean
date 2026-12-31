module

public import OAI.NumberTheory.Langlands.LatticeModifications.Moray.Pantry
public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Oriel

/-!
# Approval of static actual receipts over a unary face

One opal that meets point obligations at every deck over this terrain.
Era activation fees do not require pledge choices here.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Moray

open Filigree Wall Supply KH Filter Emission PIT
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}]
  {B : Backdrop} {o : Outpost B} {l : S.Scope o.p}
  {g : Rise l Unit} {y : ℕ → S.QuakeShape}
  {K : Set S.clock.Color} {t : Terrain l y} {f : Face} {j : ℕ}
  {I : Type} {U : UFrame I}

/-- The terrain may license a wider face than the unary palette. -/
structure Berth {p : Nat.Primes} {l : S.Scope p} (t : Terrain l y) (f u : Face) (d : Deck U) : Prop where
  sub : f ⊆ u
  fits : Terrain.Fits u t
  under : d.Under u
  covers : d.Covers f

namespace Pantry

structure Clear (P : Pantry g) (D : Daylight S) (r : Reservoir)
    (K : Set S.clock.Color) (t : Terrain l y) (f : Face) (j : ℕ) (v : S.FanMap)
    (op : Ribbon o S) : Prop extends P.Gate r K t f j where
  paid {I : Type} {U : UFrame I} {d : Deck U} {u : Face} :
    Berth t f u d →
    (P.district D v).Paid d (fun _ => t) f j K (fun _ => op)

end Pantry

variable [Serre.Available.{0}]

/-- Era inputs from Oriel and Bazaar used to distribute KH ignition. -/
structure Fuel (D : Daylight S) (r : Reservoir) (c : Census)
    (o : Outpost B) (l : S.Scope o.p) : Prop where
  oriel : Oriel o D (c.emblem l)
  census : c.Basic
  glass {g : Rise l Unit} (n) : Cutglass (polar g n)
  sound {g : Rise l Unit} {P : Pantry g} : P.Valid r →
    ∀ v, (P.district D v).Sound D (c.emblem l)
  shows {g : Rise l Unit} {P : Pantry g} : P.Valid r →
    ∀ {a} {k : Crown a}, Cutglass a → c.accept k →
    ∀ {v z}, P.L.Aligned v z →
      (P.district D v).Shows (c.emblem l) (P.L.room k z (v.coin l))

variable {D : Daylight S} {r : Reservoir} {c : Census} {P : Pantry g}
  {d : Deck U} {u : Face}
  {v : S.FanMap} {op : Ribbon o S} {a : Diadem g} {k : Crown a} {z : P.L.Seal}

lemma Fuel.issuer (h : Fuel D r c o l) (ord : g.Ordinary) (m : ℕ) :
    ∃ n ≥ m, Cutglass (polar g n) ∧ ∃ k : Crown (polar g n), c.accept k := by
  obtain ⟨n, bound, hk⟩ := crown_polar h.census ord m
  exact ⟨n, bound, h.glass n, hk⟩

namespace Pantry

lemma Gate.campaign (h : P.Gate r K t f j) (w : Fuel D r c o l)
    (age : Berth t f u d) (v : S.FanMap) :
    Campaign (P.district D v) D (c.emblem l) d (fun _ => t) u f j K :=
  ⟨w.sound h.valid v, h.toCove.host U, age.sub, age.fits.const _, age.under,age.covers⟩

lemma Gate.serve (h : P.Gate r K t f j) (w : Fuel D r c o l) (v : S.FanMap) :
    ∃ op : Ribbon o S, P.Clear D r K t f j v op := by
  obtain ⟨b, _, serve⟩ := w.oriel.sells _ (w.sound h.valid v)
  exact ⟨b t, h, fun age => serve (h.campaign w age v)⟩

namespace Clear

lemma earns (h : P.Clear D r K t f j v op) (w : Fuel D r c o l)
    (age : Berth t f u d) (cut : Cutglass a) (ok : c.accept k)
    (az : P.L.Aligned v z) (n) :
    Holds (c.emblem l) d (fun _ => t) u k.province j ∧
    Fief D (P.site k v z n) d (fun _ => t) f j (P.rate D K) (fun _ => op) 3 := by
  obtain ⟨holds, fees⟩ :=
    w.oriel.redeem (h.toGate.campaign w age v) (h.paid age)
      (w.shows h.valid cut ok az)
  exact ⟨holds, fees n⟩

lemma vested (h : P.Clear D r K t f j v op) (w : Fuel D r c o l)
    (age : Berth t f u d) (cut : Cutglass a) (ok : c.accept k)
    (az : P.L.Aligned v z) (n)
    {b} (hb : b ∈ Set.Ioo 0 (P.rate D K)) :
    Vested D (c.emblem l) d (fun _ => t) u f b (P.site k v z n) (fun _ => op) := by
  obtain ⟨holds, fee⟩ := h.earns w age cut ok az n
  exact ⟨hb.1, j, _, holds, hb.2, fee⟩

lemma ahead {P' : Pantry g} {K' v' op'}
    (h : P.Clear D r K t f j v op)
    (h' : P'.Clear D r K' t f j v' op')
    (w : Fuel D r c o l)
    (age : Berth t f u d)
    (toll : ∀ z, (0 : ℝ) < z → P.L.toll v z ≤ P'.L.toll v' z)
    {x b} (live : XP.Live f (P.rate D K) x b) (live' : XP.Live f (P'.rate D K') x b) :
    Ahead d (fun _ => t) f (fun _ => op) (fun _ => op') x b b :=
  w.oriel.ahead (h.toGate.campaign w age v) (h.paid age)
    (h'.toGate.campaign w age v') (h'.paid age) toll live live'

end Clear
end Pantry
end OAI.NumberTheory.Langlands.LatticeModifications.Moray

