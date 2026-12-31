module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plinth

/-!
# Locations for small-order lower bounds on box pressure

Recall `Plinth`. Here we only need native readings in one order; depths
are always absolute (before subtracting any base point), and indexing
by speed or regime parameter is kept separate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open FieldSetup

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}

@[ext] structure SeedPatch (q : l.Quake) (s : Bool) where
  root : q.Loupe (fun _ => s)
  mask : Jordan (Offset.Haar S.n F S.b)

namespace SeedPatch

variable {q : l.Quake} {s : Bool} (X : SeedPatch q s)

def area : ℝ := (Offset.Haar S.n F S.b).real X.mask

lemma area_nonneg : 0 ≤ X.area := MeasureTheory.measureReal_nonneg

def room (u : ℝ) (v : S.clock.Osc → ℝ) : Set q.Pair :=
  {y | y ∈ X.root.shell (u • v) ∧ y.label ∈ X.root.addr '' X.mask}

section
variable {I : Type*} {a : ℕ → S.QuakeShape} {k : ℕ} {v : I → Venue l a}

/-- Extract one native center. -/
def atRoot (P : Plinth v k) (h : P.reading = fun _ => s)
    (i : I) (r : ((v i).quake k).Loupe P.reading) :
    SeedPatch ((v i).quake k) s :=
  ⟨h ▸ r, P.mask⟩

lemma atRoot_area (P : Plinth v k) (h : P.reading = fun _ => s)
    (i : I) (r : ((v i).quake k).Loupe P.reading) :
    (atRoot P h i r).area = P.area := rfl

lemma atRoot_room_subset (P : Plinth v k) (h : P.reading = fun _ => s)
    (i : I) {r : ((v i).quake k).Loupe P.reading} (hr : r ∈ P.root i)
    {u : ℝ} {z d : S.clock.Osc → ℝ} (hz : P.base + d ≤ u • z) :
    (atRoot P h i r).room u z ⊆ P.zone i d := by
  cases P
  cases h
  rintro y ⟨ha,hb⟩
  exact ⟨r, hr, r.antitone_shell hz ha, hb⟩

end
end SeedPatch

end OAI.NumberTheory.Langlands.LatticeModifications
