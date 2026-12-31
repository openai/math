module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Radio.Rainbow
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Inn

/-!
# The universal label after a change of presentation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Radio

open CategoryTheory Sites Shape

variable {k l : Type} [Field k] [Field l] {D : Clock k} {E : Clock l}
variable {G : Type} [Group G] [TopologicalSpace G]

/-- Timed label. -/
abbrev Hue (D : Clock k) (G : Type) [Group G] [TopologicalSpace G] :=
  TransLaw D.floor (G × Disc Time)

namespace Hue

variable (L : Hue D G)

abbrev temp := L.push (.fst _ _)
abbrev cold := (temp L).pull D.deck.incl

structure Sound : Prop where
  cold : Universal (cold L)
  snd {X Y} (f : X ⟶ Y) (x) : (L.trans f x).2 = Disc.of (D.deck.tag f)⁻¹

variable {L}

def spun (s : Sound L) : TimeLift Time (cold L) where
  deck := D.deck
  flow := L
  incl f x := Prod.ext rfl (by rw [s.snd]; simp)
  snd := s.snd

theorem Sound.universal (s : Sound L) : Universal L :=
  (spun s).universal s.cold

theorem Sound.view [IsTopologicalGroup G] (L : Hue E G) (s : Sound L)
    {e} (r : Link e D E) (h : r.Dense) :
    Sound (D := D) (L.view r.below) where
  snd f x := (s.snd (r.arr f) x).trans (by rw [r.tag])
  cold := by
    unfold Link.Dense at h
    have : Hue.cold (D := D) (L.view r.below) = (Hue.cold L).view r.top :=
      TransLaw.ext (fun f x => by
        change (L.trans (r.arr (D.deck.incl.map f)) x).1 = _
        erw [r.incl]; rfl)
    rw [this]
    exact s.cold.view _
theorem Sound.rain
    (s : Sound L)
    {S T : Type} [Finite S] [Finite T]
    {σ : Sheeting G S} {P : Sheet D.floor T}
    (u : Knot ((temp L).push σ) P) (A : Tint P) :
    ∃ ν, ∃ g : Polar σ ν, Nonempty (Tint.KnotOver u (sky (temp L) g) A) := by
  obtain ⟨τ,h,k⟩ := rainbow (σ := σ.parallel Time) s.universal u A
  obtain ⟨ν,rfl⟩ : ∃ ν : Sheeting G (S × Poles), τ = ν.parallel Time :=
    ⟨_,Sheeting.parallel_unique Canvas.time_roots τ⟩
  exact ⟨_,⟨fun g => h.proj (g,1),fun g => h.swap (g,1)⟩,k⟩

end Hue
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Radio
