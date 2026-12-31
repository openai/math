module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Depot
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Chorus
import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Barrel.Shiny

/-!
# Press pitches at all rounds
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace LatticeModifications.Sleeve

open PIT Supply Filter Cube
open scoped Ac

open Mandate
open scoped _root_.Topology

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
    {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {P : Site l y}
    {I : Type} {M : Machine I}

open Cuisine
variable {r : Cab M P}

open Peak Rees LongBridge
variable [Serre.Available.{0}]

namespace Boost

/-- A boost run at a printshop. -/
structure Run (r : Cab M P) where
  c : Census
  g : Sovereign
  h : ℚ
  wash : Wash r.U r.lamp r.bare.lamp
  recipe : Recipe r.U r.bare.lamp (Worth.Mask S)
  e : Staff M
  w : Printshop r e
  m : Boost P
  J : UFrame ℕ
  b : Slate r
  depot : Depot c g h wash recipe w
  warm : m.Warm J b wash.S
  staged : m.Staged J c g
  poised : m.Poised J b c g h w

namespace Run

variable (k : Run r) {i : ℕ} {z : Worth.Mask S}
abbrev plan := k.b.plan k.recipe

variable (o : k.m.RoundAt i z)
abbrev Good := k.m.choose o ∧ o.j.Valid k.c k.g
abbrev pitch : Pitch k.plan i z :=
  ((k.w o.j).barrel k.h).pitch k.wash k.plan i z (o.yaw r k.e) (k.m.d i) (k.m.earn o)

abbrev stamp :=
  ((k.w o.j).barrel k.h).stamp k.wash k.plan i z (o.yaw r k.e) (k.m.d i) (k.m.earn o)

def choir : Choir k.plan where
  live := Thick
  casts {i z} D st := ∃ o : k.m.RoundAt i z, k.Good o ∧
    (⟨k.pitch o, k.stamp o⟩ : Σ d : Pitch _ _ _, d.Stamp) = ⟨D, st⟩

lemma every {q : ∀ D : Pitch k.plan i z, D.Stamp → Prop}
    (h : ∀ o : k.m.RoundAt i z, k.Good o → q (k.pitch o) (k.stamp o)) :
    k.choir.Every i z q := by
  rintro _ _ ⟨o,g,e⟩
  cases e
  exact h o g

include k in
lemma live : ∃ z : Worth.Mask S, Thick z := by
  obtain ⟨z,_,t⟩ := k.depot.cover ⊥
  exact ⟨z,t⟩

lemma casting (t : Thick z) :
    ∀ᶠ i in k.J.f, ∃ D : Pitch k.plan i z, ∃ ok, k.choir.casts D ok :=
  (k.staged _ t).mono fun _ ⟨o,g⟩ => ⟨_,_,o,g,rfl⟩

lemma solo : k.choir.Every i z Choir.Solo := k.every fun o g =>
  ⟨((k.depot.edition g.2).shiny k.b i).works k.depot.sat,
   fun h => h.repad (show 0 ≤ r.wheel.pad by change (0:ℚ) ≤ 2; decide) r.wheel.starts⟩

lemma stops (t : Thick z) {a x u} (l : k.b.lease a x u) :
    ∀ᶠ i in k.J.f, ∀ o : k.m.RoundAt i z, k.Good o → Stands k.h k.w o a x u :=
  (k.poised.stops t l).mono fun _ p o g => p o g.1 g.2

lemma crosses (t : Thick z) {a x u u'} (l : k.b.lease a x u) (l' : k.b.lease (!a) x u')
    (cross : k.b.cross a x u u' z) :
    ∀ᶠ i in k.J.f, k.choir.Every i z (fun D _ => D.Crosses a x u u') := by
  filter_upwards [k.stops t l,k.stops t l',k.poised.crosses t l l' cross]
    with i s t c
  exact k.every fun o g => c o g.1 g.2 (s o g) (t o g)

omit [Serre.Available] in
lemma slot_wheel {A m x} {E : Battery M} {c}
    (h : Slot (r.station P.F) A m x E c) :
    Slot (M := M) r.wheel A m x E c :=
  h.repad (show 0 ≤ r.wheel.pad by change (0:ℚ) ≤ 2; decide) r.wheel.starts

lemma dead (t : ¬Thick z) {a x u} (l : k.b.lease a x u) :
    ∀ᶠ i in k.J.f, k.plan.Dead i z a x u := by
  obtain ⟨y,e,h⟩ := k.depot.cover z
  filter_upwards [k.staged y h,k.stops h l] with i ho stops
  obtain ⟨o,g,j⟩ := ho
  have s := stops o ⟨g,j⟩
  refine ⟨k.warm.dead t l,fun slot => (k.depot.edition j).dead e t s.balanced slot ?_⟩
  exact (s.rod (slot_wheel slot)).opened (u := 0)
    ⟨le_rfl,add_nonneg s.nn (mul_nonneg (by decide) s.reserve.le)⟩
