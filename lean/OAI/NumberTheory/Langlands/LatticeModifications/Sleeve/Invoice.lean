module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Capsule

/-!
# Base payment for strides
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace LatticeModifications.Sleeve

open PIT Supply Filter Cube
open scoped Ac

open Peak Rees Wall

variable {r : Roster} {S : Wall.Shape r}
    {I : Type} {M : Machine I} {x y : Pod S M} {v : Arena S M}

variable {H : Heart} {K : Type} (B : Bourse x y H K) (p : Duo x y v)
    {n : ℕ}
    {Ym : Fin n → I → Tokens} {G : Battery M}

open Cuisine

/-- Every sticker-edge payment, individually, of a tuple. -/
def SendsTick (tick : Seat x y) (f : ∀ j, StepOp (Ym j) G) :=
  ∀ {h : ℚ}, 0 < h →
  ∀ {q q' : Seat x y}, q.Fits p h → q'.Fits p h → Seat.Hop tick q q' →
    ∀ {A A' m} {E : Battery M} {c},
      Slot (M := M) v.wharf.st A m q.cost (fun i => E i ⊗ₒ G i) c →
      Slot (M := M) v.wharf.st A' m q'.cost (fun i => E i ⊗ₒ G i) c →
      ∀ j,
        (∀ᶠ i in v.wharf.st.U.f, CatWords (A i) (Ym j i) (A' i)) →
        B.pays
          (q.bracket (ticket A E G))
          (q'.bracket (ticket A' E G))
          (strideEdge (f j) A A' E)

/-- Base payments close. -/
def Settles :=
  ∀ {N : ℕ} {h : ℚ}, 0 < h → ∀ (a : Vtx N → Bracket x y)
      (e : ∀ s t, Edge s t → Lots (a s) (a t)),
    (∀ t, (a t).Open p h) →
    (∀ s t ε, B.pays (a s) (a t) (e s t ε)) →
    (∀ᶠ i in v.wharf.st.U.f, (⟨fun t => (a t).box,e⟩ : Cuisine.Box M N).Diamond i) →
    ∀ k,
      let X t := B.base.obj (a t)
      let f s t ε := B.base.map (e s t ε)
      supply X f (fun _ => ⊤) (fun _ => ⊥) k ≤ demand X f (fun _ => ⊤) (fun _ => ⊥) k

/-- Base payments honored for authorized coupons, and settling. -/
structure Invoice (X : Schedule M x.P.Yaw) (Y : Schedule M y.P.Yaw) : Prop where
  bills : Settles B p
  left {N : ℕ} {A : Fin N → I → Tokens} {E : Battery M}
      {f : ∀ j, StepOp (A j) E} {w a} :
      Voucher x.wharf.st X w a f → SendsTick B p (.left w a) f
  right {N : ℕ} {A : Fin N → I → Tokens} {E : Battery M}
      {f : ∀ j, StepOp (A j) E} {w b} :
      Voucher y.wharf.st Y w b f → SendsTick B p (.right w b) f
