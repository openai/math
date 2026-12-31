module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Permit
public import Mathlib.NumberTheory.NumberField.House
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The group, tick and prices for a local experiment

This file is basic data shared between the label and matrix sides of
the argument (group is absolute Galois, tiny inertia chosen once).

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

open NumberField Filter

variable (G E : Type) [Group G] [Field E] [NumberField E]

/-- Data of the experiment.

* `I` tiny inertia
* `w` Weil operator, with growth multiplier `speed`
* `tick`: pairs of a group element and an integral trace scalar
* `near`: depth congruence
-/
structure Script where
  I : Subgroup G
  w : G
  speed : ℝ
  speed_pos : 0 < speed
  tick : G → 𝓞 E → Prop
  near : ℕ → G → G → Prop

variable {G E} {S : Script G E}

/-- One board with group labels, at a price per high side. -/
structure Show (G : Type) (b : Board) where
  lo {l : b.Low} : b.L l → G → Prop
  hi {h : b.High} : b.H h → G → Prop
  price : b.High → ℝ
  low : G → b.Low
  cue : G → b.High
  slot : Option G → ℕ → b.High
  price_nn (h) : 0 ≤ price h
  lo_surj {l} (x : b.L l) : ∃ g, lo x g
  hi_surj {h} (x : b.H h) : ∃ g, hi x g
  vertex (h : b.High) : Nonempty (b.H h)
  low_vertex (l : b.Low) : Nonempty (b.L l)
  orb_surj (h) : Function.Surjective (b.orb h)

variable {a b : Board} (Q : Show G b)

def Show.atOrbit {h} (o : b.O h) (g : G) : Prop :=
  ∃ x, b.orb h x = o ∧ Q.hi x g

omit [Group G] in
theorem Show.orbit_surj {h} (o : b.O h) : ∃ g, Q.atOrbit o g := by
  obtain ⟨x,rfl⟩ := Q.orb_surj _ o
  obtain ⟨g,hg⟩ := Q.hi_surj x
  exact ⟨g, x, rfl, hg⟩

omit [Group G] in
def Show.pick {h} (o : b.O h) : G := (Q.orbit_surj o).choose

omit [Group G] in
theorem Show.pick_spec {h} (o : b.O h) : Q.atOrbit o (Q.pick o) :=
  (Q.orbit_surj o).choose_spec

/-- A show following the script. The cap controls prices at
critical sides and the initial late shifts. -/
structure Show.Plays (S : Script G E) (n slots coarse fine : ℕ) (cap : ℝ) : Prop where
  lo_near {l} {x : b.L l} {g g'} : Q.lo x g → Q.lo x g' → S.near fine g g'
  hi_near {h} {x : b.H h} {g g'} : Q.hi x g → Q.hi x g' → S.near fine g g'
  orbit {h} (x : b.H h) {g} : Q.atOrbit (b.orb _ x) g → ∃ i ∈ S.I, Q.hi x (i*g)
  edge {l h x y} : b.Edge l h x y →
    ∃ u v t, Q.lo x u ∧ Q.hi y v ∧ S.tick (v * u⁻¹) t ∧
      house (t : E) ≤ Q.price h * Real.exp (Real.sqrt n)
  low_close {g} {x : b.L (Q.low g)} {u} : Q.lo x u → S.near coarse u g
  critical (g) : ¬ b.Late (Q.cue g)
  cue_price (g) : Q.price (Q.cue g) ≤ cap
  cue_close {g} {x : b.H (Q.cue g)} {v} : Q.hi x v → S.near coarse v g
  cue_match (g) (i : S.I) : ∃ f, b.Match (Q.cue (i.val*g)) (Q.cue g) f ∧
    ∀ x v, Q.atOrbit (f (b.orb _ x)) v → ∃ j ∈ S.I, Q.hi x (j*v)
  late (p) {d} : d ≤ slots → b.Late (Q.slot p d)
  slot_price (p) {d} : d ≤ slots → Q.price (Q.slot p d) ≤ cap * S.speed ^ d
  slot_close {g} {x : b.H (Q.slot (some g) 0)} {v} : Q.hi x v → S.near coarse v g
  slot_match (p) {d} : d ≤ slots →
    ∃ f, b.Match (Q.slot p 0) (Q.slot p d) f ∧
      ∀ o g, Q.atOrbit o g → Q.atOrbit (f o) (S.w ^ d * g)

/-- Large scale initial slot displaced by `gap` Weil steps from the
small scale. Hence orbits map back via an inverse. -/
structure Show.Twin (S : Script G E) (gap : ℕ) (link : Link a b)
    (P : Show G a) (Q : Show G b) : Prop where
  low (g) : ∃ f, link.MatchLow (Q.low g) (P.low g) f ∧
    ∀ x u, Q.lo x u → P.lo (f x) u
  late : ∃ f, link.MatchLate (Q.slot none 0) (P.slot none 0) f ∧
    ∀ o g, Q.atOrbit o g → P.atOrbit (f o) ((S.w ^ gap)⁻¹ * g)

def slim (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

theorem slim_pos (n) : 0 < slim n := by unfold slim; positivity

theorem slim_le (n) : slim n ≤ 1 :=
  inv_le_one_of_one_le₀ (le_add_of_nonneg_left (by positivity))

/-- Supply of playable shows for mixed-word extraction. -/
def Script.Live (S : Script G E) (perm : Permit) : Prop :=
  ∀ slots k C : ℕ, ∀ᶠ n : ℕ in atTop,
    ∃ a b, ∃ link : Link a b, perm n link ∧
      ∃ P : Show G a, P.Plays S n slots k (C*n) (slim n)

/-- Supply of linked playable pairs for two-scale extraction. -/
def Script.LiveTwo (S : Script G E) (perm : Permit) : Prop :=
  ∃ D : ℕ, ∀ slots k C : ℕ, ∀ᶠ n : ℕ in atTop,
    ∃ a b, ∃ link : Link a b, perm n link ∧
      ∃ (P : Show G a) (Q : Show G b),
        P.Plays S n slots k (C*n) (slim n) ∧
        Q.Plays S n (slots + 2^n) k (C*2^n) (S.speed^(D*n)) ∧
        Show.Twin S (D*n) link P Q

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan
