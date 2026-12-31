module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef.Regatta
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Seawall
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Trolley.Woven.Cross
public import OAI.NumberTheory.Langlands.BUP.Tempo
public import OAI.NumberTheory.Langlands.BUP.Inlet

/-!
# The inputs from the lease comparison

Two enhanced comparison problems, solved here at the cloth level,
restricted along a fixture.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef
open Supply PIT Emission DG _root_.CategoryTheory Seawall Drape Filter

set_option autoImplicit false

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}
variable {L : Type} {W : UFrame L} {H : L → Type} {Z : ∀ i, UFrame (H i)}
variable {M : Type} [GeneralizedBooleanAlgebra M]
variable {π : (W.bind Z).Reindex U} {h : Perch x U F G m}
variable {t : Trolley h M} {r : ∀ i, Trolley (slice π h i) M}

structure Fair {A : DGCat.{0}} [Stable A] {D : L → DGCat.{0}}
    [∀ i, Stable (D i)] (K : BUP W D)
    (P : Price A.triCat) (Q : BUP.Prices D) (f : A ⟶ K.cat) : Prop where
  matchesNow : K.MatchesNow Q
  display : P.Display matchesNow.fare f.h
  complete : matchesNow.fare.DirectComplete

variable (π h) in
abbrev priceX z (i : L) := (slice π h i).vX.P.price z
variable (π h) in
abbrev priceY z (i : L) := (slice π h i).vY.P.price z

variable [RoofLaw] (t r)

structure Harbor (s : ℕ → ℕ) where
  ci : W.CI
  valid : ∃ p, h.ValidAt p s
  woven : t.Woven
  safe : ∀ᶠ i in W.f, (r i).Woven ∧ (r i).Safe
  fairX z : z ∈ F.cone.tube →
    Fair (tankX π h) (h.vX.P.price z) (priceX π h z) (fx π h)
  fairY z : z ∈ G.cone.tube →
    Fair (tankY π h) (h.vY.P.price z) (priceY π h z) (fy π h)

  J : DG.Graph
  j : J.Map h.net
  fixture : Fixture h.hedgeX.grove h.posGen j
  dap : ∀ i, J.Dap (slice π h i).net
  inlet : (tankX π h).Inlet dap (fun i => (slice π h i).posGen)
    ((h.posGen.pre j).post (fx π h).h)

  boardS (d) : RayOK s F d →
    ∃ (p : Rod h d) (a : L → Prop) (q : ∀ i, a i → Rod (slice π h i) d)
      (s : Scanner (tankY π h).cat),
      let l := lineHigh d.degree
      let c := (t.SPlane p).post (fy π h).h
      (d.stencil F).origin = 0 ∧
      (∀ᶠ i in W.f, a i) ∧
      s.Good ∧ c.Fat t.Ω s l ∧ Spreads h.hedgeX.grove h.posGen c l ∧
      Nonempty (Regatta dap (c.pre j) (fun i e => (r i).SPlane (q i e)) l)

  boardT p : t.HotY p → (∀ u : L → Prop, (∀ᶠ i in W.f, u i) →
    ∀ f : ∀ i, u i → (slice π h i).tY.Packet,
      (∀ i e, Retook π p i (f i e) ∧ (r i).HotY (f i e)) →
      ∃ (a : L → Prop) (sub : ∀ i, a i → u i)
        (s : Scanner (tankX π h).cat),
        let c := (t.TPlane p).post (fx π h).h
        (∀ᶠ i in W.f, a i) ∧
        s.Good ∧ c.Fat t.Ω s pointHigh ∧
        Nonempty (Regatta dap (c.pre j)
          (fun i e => (r i).TPlane (f i (sub i e))) pointHigh))

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef
