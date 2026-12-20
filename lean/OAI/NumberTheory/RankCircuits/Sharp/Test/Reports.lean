module

public import OAI.NumberTheory.RankCircuits.Sharp.Test.Station

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open DeskTheory Encoder Spectrum NumberField
open Flow (Test Read)

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [IsGalois ℚ K]
    {S : Scene} {T : Tripods S} {P : Setup F S} {α β : Type}

variable {x : Desk P α} {y : Desk P β} {v : FinPlace F}

lemma Station.vanish (s : Station K T x v) {A : Type} {f : α → A}
    (h : x.Vanish f) (c : s.u.R.Hue) :
    s.u.Frozen c (f ∘ s.sym) := by
  have g := (s.u.frozen_vanish _).mpr ((h.world v).carry (s.carry.comp f))
  intro a b blind
  refine g (fun signal quiet => blind signal ?_)
  exact fun p => (bot_le (a := c.ink)) (quiet p)

lemma vanish_of [Probing P] {A : Type} {f : α → A}
    (h : ∀ v (s : Station K T x v), s.u.Frozen s.u.zero (f ∘ s.sym)) :
    x.Vanish f :=
  fun v => ((Station.home K T x v).u.frozen_vanish _).mp (h v _)

/-- A decoder on demand. -/
def Localized (S : Scene) (ϖ : 𝓞 K) :=
  ∀ {α : Type} [Finite α] (u : Radio K S two α), ∃ r, Nonempty (u.Decoder ϖ r)

/-- If every decoder freezes the input symbol the specialized desk
has no entropy. -/
lemma Step.e_zero [Probing P] {ϖ : 𝓞 K}
    {cost : ℝ} {prev : β → α} (k : Step K T x y prev cost)
    (loc : Localized S ϖ) {z : Desk P β} (hz : y.Carries id z id)
    (h : ∀ v : FinEmb F two, ∀ s : Station K T z ⟨two,v⟩,
      ∀ r (d : s.u.Decoder ϖ r), s.u.Frozen d.hue (prev ∘ s.sym)) :
    z.e = 0 := by
  let v : FinEmb F two := Classical.ofNonempty
  let s := Station.home K T z ⟨two,v⟩
  obtain ⟨r,⟨d⟩⟩ := loc s.u
  exact Probing.quiet z ⟨two,v⟩ ((d.frozen_quiet s.sym).mp
    (k.clear _ (s.post hz) d.hue (h v s r d)))

end OAI.NumberTheory.RankCircuits.Sharp
