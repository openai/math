module

public import OAI.NumberTheory.Langlands.LatticeModifications.Staff
public import OAI.NumberTheory.Langlands.LatticeModifications.Faint
public import OAI.NumberTheory.Langlands.LatticeModifications.Walk
public import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.Witness
public import OAI.NumberTheory.Langlands.LatticeModifications.SimplexDefs

/-!
# Lower raw slot request

At long depth, mark one interior direction in the accepted cone.
For the large-depth estimates one needs small masks near their feet.
The allowed size needn't shrink as the requested precision grows.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Station
open MGL Filter
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type*} {U : UFrame I}

variable [GenericKit.{0}]
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]

/--
Raw saturation request at one slot with walk fuel.
Not a function of era; requested precision and prices may vary monotonically
as you make more requests.
-/
def Release (r : Station I l y) (A : Badges) (k : ℕ) (f : Badge)
    (c : Capsule C (r.poses A)) (v : Viewport U) (n : ℕ)
    (Ω : AutoSpace S.n F → Set (Offset S.n F)) : Prop :=
  ∀ a b h : ℝ, 0 < a → a < b → b < h → ∀ ε : ℝ, 0 < ε →
    ∃ δ > (0:ℝ), ∀ᶠ R : ℝ in atTop, ∀ X : Plinth r.v k,

      (y k).Accepts X.reading (r.s0.side f.col) → X.Faint U n Ω → ‖X.base‖ ≤ δ * R →
      c.Witness v (X.jobs r A v.width (R • r.walk f)) b h
        ((1-ε) * (h-b) * (r.s0.sigma A * X.area * simplexVol (R • r.walk f) a))

lemma Release.mono {r : Station I l y} {A k f} {c : Capsule C (r.poses A)} {v : Viewport U}
    {n n' Ω Ω'} (h : r.Release A k f c v n Ω) (hn : n' ≤ n) (hs : Ω' ≤ Ω) :
    r.Release A k f c v n' Ω' := by
  intro a b d ha hb hd ε hε
  obtain ⟨δ,hδ,h⟩ := h a b d ha hb hd ε hε
  exact ⟨δ,hδ,h.mono fun R hR X hx fx => hR X hx (fx.mono hn hs)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Station

