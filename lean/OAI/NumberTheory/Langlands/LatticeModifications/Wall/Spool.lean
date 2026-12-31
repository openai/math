module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Inspection
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bean.Redeems.Redeem

/-!
# A spool of calibrated primitive-price requests

API wrapping away how the strata/determinants are made. Once a linear
order is chosen on the appearing signatures (called songs), and a positive
rational weighting is chosen, we supply the woven Lace with numerical
redemption as in `Bean.Redeems.Redeem` for any forest inspecting that Lace. The predicate
`asks` abstracts over the specific physical receipt test; this allows us to
ask for redemption relative to any of the many physical frames behind a
single touch, with the choice made long *after* the inspection accuracy.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG

variable {R : Roster} {S : Shape R} {O : Layer S}

structure Spool (X : Farm O) (A : Type) (β : A → Type) where
  songs : Set (∀ a, β a)
  horiz : A → EPicR X.special.gd
  asks : X.param.Touch → ((∀ a, β a) → (A → ℝ) → ℝ → Prop) → Prop

namespace Spool

variable {X : Farm O} {A : Type} [Fintype A] {β : A → Type}
  (s : Spool X A β)

def Delivers {B I : Type} (π : I → ∀ a, β a) (χ : B → A → ℝ)
    (w : Bean X.param.Touch B I) (D : ℝ) : Prop :=
  ∀ z test, s.asks z test → w.Redeems χ D z (test <| π ·)

structure Woven {B I : Type} [LinearOrder I] (π : I → ∀ a, β a) (χ : B → A → ℝ)
    (l : Lace X.special.gd B I) : Prop where
  valid : l.Valid
  horiz (b) : l.horiz b = ∑ a, χ b a • s.horiz a
  delivers {w} : w.Inspects l → ∃ D > 0, s.Delivers π χ w D

variable [∀ a, PartialOrder (β a)]

structure Valid : Prop where
  mono {z t t'} : s.asks z t → (∀ y ∈ s.songs, ∀ f d, 0 < d → t y f d → t' y f d) →
    s.asks z t'
  finite : s.songs.Finite
  nonempty : Nonempty X.special.space.Pt → s.songs.Nonempty
  weave {B I : Type} [LinearOrder I] (π : I → ∀ a, β a) (χ : B → A → ℝ) :
    Set.range π = s.songs → (∀ i j, π j ≤ π i → i ≤ j) →
    (∀ b a, 0 < χ b a) → (∀ b a, ∃ q : ℚ, χ b a = q) →
    ∃ l, s.Woven π χ l

variable {s}

/-- Choose a song order from an injective score. -/
lemma Valid.spin (h : s.Valid) (score : (∀ a, β a) → ℝ)
    (hm : MonotoneOn score s.songs)
    (hi : Set.InjOn score s.songs) :
    ∃ (I : Type) (_ : Fintype I) (_ : LinearOrder I) (π : I → ∀ a, β a),
      Set.range π = s.songs ∧ (∀ i j, π j ≤ π i → i ≤ j) ∧ StrictAnti (score ∘ π) := by
  use s.songs, h.finite.fintype, LinearOrder.lift' (fun x => OrderDual.toDual (score x.val))
    (fun i j hx => Subtype.ext (hi i.prop j.prop hx)), Subtype.val
  exact ⟨by ext; simp, fun i j => hm j.property i.property, fun _ _ e => e⟩

end Spool
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
