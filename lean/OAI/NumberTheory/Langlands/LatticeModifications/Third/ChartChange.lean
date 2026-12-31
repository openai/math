module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.LatticeModificationsWindow
public import OAI.NumberTheory.Langlands.LatticeModifications.Synch

/-!
# Transport between charts

Here we prepare to give a second variant in the anchor conventions for the
pressure Saturation theorem (MS `force:unary`). A `ChartChange` relates
strings of one chart to strings of another one. We will use this interface
for a specific finite chain of exchanges and rotations.
No coherence between
transports along different chains is claimed or needed here.
The `Law` is the API we require of such a change of anchor chart.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Third

open FieldSetup

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p}

/-- One side (order); discrete data without tags. We work at one slot here. -/
structure Chart (_l : S.Scope p) where
  shape : S.QuakeShape
  side : Bool

abbrev TagList (_l : S.Scope p) := S.clock.Panel → StringTag p

abbrev quake (a : S.QuakeShape) (t : TagList l) : l.Quake := ⟨a, t⟩

abbrev Chart.String (a : Chart l) (t : TagList l) := (quake a.shape t).String a.side

/-- `exit` gives the tags after the chart change.
`via` relates a string to a possible result of the transport. -/
structure ChartChange (a b : Chart l) where
  exit : TagList l → TagList l
  via (t : TagList l) : a.String t → b.String (exit t) → Prop

namespace ChartChange

variable {a b c : Chart l} {base : TagList l}

abbrev Output (r : ChartChange a b) (t : TagList l) := b.String (r.exit t)

def thenVia (r : ChartChange a b) (s : ChartChange b c) : ChartChange a c where
  exit := s.exit ∘ r.exit
  via t x z := ∃ y, r.via t x y ∧ s.via (r.exit t) y z

open Tags.String

/-- We require equivariance for marking changes,
uniform properness (in terms of denominator bounds for the
reduction of the endpoint lattice), totality of the transport
for tags near the base, and a depth estimate comparing the transport
at such tags to the transport at the base. We will apply this with
base = limiting tag list. -/
structure Law (r : ChartChange a b) (base : TagList l) : Prop where
  shift {t x y} : r.via t x y → ∀ j, r.via t
    ((quake a.shape t).shift j x) ((quake b.shape (r.exit t)).shift j y)
  bound (n : ℕ) : ∃ m : ℕ, ∀ {t x y}, r.via t x y → y.Bounded n → x.Bounded m
  depth (d : ℝ) (hd : 0 < d) : ∃ e > (0:ℝ), ∀ {t : TagList l}, TagSynch e base t →
    TagSynch d (r.exit base) (r.exit t) ∧
    (∀ x, ∃ y, r.via t x y) ∧
    ∀ {x₀ y₀ x y}, r.via base x₀ y₀ → r.via t x y → Synch e x₀ x → Synch d y₀ y

theorem Law.thenVia {r : ChartChange a b} {s : ChartChange b c}
    (hr : r.Law base) (hs : s.Law (r.exit base)) :
    (r.thenVia s).Law base where
  shift := by
    rintro _ _ _ ⟨_, h, k⟩ j
    exact ⟨_, hr.shift h j, hs.shift k j⟩
  bound n := by
    obtain ⟨m, hm⟩ := hs.bound n
    obtain ⟨m', hm'⟩ := hr.bound m
    use m'
    rintro _ _ _ ⟨_, h, k⟩ hz
    exact hm' h (hm k hz)
  depth d hd := by
    obtain ⟨e, he, g⟩ := hs.depth d hd
    obtain ⟨e', he', f⟩ := hr.depth e he
    refine ⟨e', he', fun ht => ?_⟩
    obtain ⟨k, total₁, synch₁⟩ := f ht
    obtain ⟨k', total₂, synch₂⟩ := g k
    refine ⟨k', ?_, ?_⟩
    · intro x
      obtain ⟨y, h⟩ := total₁ x
      obtain ⟨z, h'⟩ := total₂ y
      exact ⟨z, y, h, h'⟩
    · rintro _ _ _ _ ⟨_, h, h'⟩ ⟨_, i, i'⟩ hx
      exact synch₂ h' i' (synch₁ h i hx)

end ChartChange

lemma pair_bound {q : l.Quake} (x : q.Pair) (s t : Bool) {m : ℤ} :
    (x.string s).Bounded m ↔ (x.string t).Bounded m := by
  have f (u) : (x.string u).Bounded m ↔ ((x.string u).lat 0).Bounded m :=
    Tags.String.bounded_iff_zero
  rw [f, f]
  have h := x.compat.2 0 0 (by simp)
  cases s <;> cases t <;> first | rfl | rw [h]

end OAI.NumberTheory.Langlands.LatticeModifications.Third
