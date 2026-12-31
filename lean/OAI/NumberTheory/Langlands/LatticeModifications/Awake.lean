module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Dial
public import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Placard

/-!
# Coupons eligible at any of a prescribed set of roots

Same data as a banner coupon. No need to bundle the root:
the sale only depends on the rerouted coupon, not the choice of
eligibility witness. At a dial use the roots awake under its
horizon clearance.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Anchor Oasis

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}
  {I : Type}

abbrev Anchor.Banner.withRoot (b : Banner l a) (r : l.RootDay a) : Banner l a :=
  { b with root := r }

namespace Multi

variable {b : Banner l a} {v : I → Venue l (fun _ => a)}

def awake (D : Daylight S) (g : Dial l a) :=
  {r : l.RootDay a | D.horizon r g.K g.σ ≤ g.hi}

abbrev turn (r : l.RootDay a) (d : b.Plaint v) : (b.withRoot r).Plaint v :=
  ⟨d.port, d.q, d.c⟩

def Valid (R : Set (l.RootDay a)) (U : UFrame I) (d : b.Plaint v) :=
  ∃ r ∈ R, (turn r d).Valid U

def Good (R : Set (l.RootDay a)) (U : UFrame I) (Ω : Plaque S) (d : b.Plaint v) :=
  Valid R U d ∧ d.port.Inside Ω

variable {U : UFrame I} {Ω : Plaque S} {R R' : Set (l.RootDay a)} {d : b.Plaint v}

lemma good_iff : Good R U Ω d ↔ ∃ r ∈ R, (turn r d).Good U Ω := by
  constructor
  · rintro ⟨⟨r,a,b⟩,c⟩
    exact ⟨r,a,b,c⟩
  · rintro ⟨r,a,b⟩
    exact ⟨⟨r,a,b.toValid⟩,b.inside⟩

lemma valid_singleton : Valid {b.root} U d ↔ d.Valid U := by
  simp only [Valid, Set.mem_singleton_iff, exists_eq_left]

lemma good_singleton : Good {b.root} U Ω d ↔ d.Good U Ω := by
  simp only [good_iff, Set.mem_singleton_iff, exists_eq_left]

lemma Valid.mono (s : R ⊆ R') : Valid R U d → Valid R' U d := by
  rintro ⟨r, a, b⟩
  exact ⟨r, s a, b⟩

lemma Good.mono (s : R ⊆ R') (h : Good R U Ω d) : Good R' U Ω d :=
  ⟨h.1.mono s,h.2⟩

section
open Almanac
variable {B : Backdrop} [GenericKit.{0}] {o : Outpost B} {l : S.Scope o.p}
  {b : Banner l a} {T : I → Terrain l (fun _ => a)} {s : I → Shipment}

/-- The same placard after changing root. -/
abbrev change (r : l.RootDay a) (P : Placard o b T s) : Placard o (b.withRoot r) T s :=
  ⟨P.x,P.z⟩

theorem sale_change (r : l.RootDay a) (P : Placard o b T s) (d) :
    (change r P).sale (turn r d) = P.sale d := by
  have z (v c) : (b.withRoot r).centerZ v c = b.centerZ v c := rfl
  funext i
  unfold Placard.sale Placard.receipt
  rw [z]

end
end Multi

end OAI.NumberTheory.Langlands.LatticeModifications
