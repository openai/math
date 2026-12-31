module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Shines
public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Aura
public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Bank
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Stable
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shoaling

/-!
# Bare barometer: API
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest

set_option autoImplicit false

open PIT Mandate

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {M : Machine I} {P : Site l y}

variable (r : Cab M P)

variable [Serre.Available.{0}]

/-- One geometry of positive area. -/
structure Wealthy {Ω : Worth.Mask S} (e : Eagle P.s Ω) : Prop where
  valid : e.Valid
  rent : e.rent = P.rent
  bank : Clerk.Bank (r.floor e) P.feather.paint
  stable : (r.floor e).Stable
  aura : Clerk.Aura (r.floor e) P.feather.paint

structure Rich (c : CurtainFor r) : Prop extends Fair r c where
  aboard : Aboard r.wheel r.lamp
  all (Ω : Worth.Mask S) (pos : 0 < Worth.mass Ω Ω) :
    ∃ e : Eagle P.s Ω, Wealthy r e

-- ERA callers activate Corona in a closure file.
class Corona : Prop where
  shines
    {D : Type} [Field D] [NumberField D] {T : FieldSetup D}
    {q : Nat.Primes} {l₁ : T.Scope q} {y₁ : ℕ → T.QuakeShape}
    {J : Type} {N : Machine J} {Q : Site l₁ y₁}
    {r' : Cab N Q} {c : CurtainFor r'} (h : Rich r' c) (j : ℚ) : Shines r' c j

variable {r} {j : ℚ} {x : Qty} {Ω : Worth.Mask S} {e : Eagle P.s Ω}

omit [Serre.Available] in
lemma snow_iff_broad (hev : e.Valid) (rent : e.rent = P.rent) :
    Snow P j x ↔ Clerk.Broad e r.wheel P.feather.paint x j := by
  have hw : e.O.wide (hue P j x) ↔ P.rent.Wide (hue P j x) := by
    rw [hev.wide, rent]
  exact ⟨fun h => ⟨h.white, Rat.cast_pos.mpr h.pos, hw.mpr h.wide⟩,
    fun h => ⟨h.white, hw.mp h.wide⟩⟩

lemma Wealthy.fund (h : Wealthy r e) (w : Snow P j x) (d) :
    Clerk.Fund (r.floor e) P.feather.paint d 0 x j :=
  .inl ⟨rfl, (snow_iff_broad h.valid h.rent).mp w⟩

lemma chest_eq (d) (a) : Clerk.chest (r.floor e) d 0 x a = chest r Ω x a := rfl

omit [Serre.Available]

open Supply

variable {a : Batch M.N} {ys : I → Qty} {m : I → Marker} {k : ℝ}

lemma swell_restyle {s : PIT.Station I} (z : Swell M s x a ys m k) (pad trim starts) :
    Swell M {s with pad, trim, starts} x a ys m k :=
  ⟨⟨⟨z.marked.approaches, z.marked.allowed, z.marked.term⟩,
    ⟨z.marked.regular.spare, z.marked.regular.regular⟩, z.marked.badge, z.marked.mass⟩,
    z.white, z.mass⟩

lemma audience (z : Swell M (station r) x a ys m k) :
    Clerk.Audience r.wheel x a := by
  have v : Swell M {r.wheel with pad := 0} x a ys m k := swell_restyle z 0 _ _
  exact ⟨v.marked.swarm le_rfl v.white, m, v.marked.badge⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest
