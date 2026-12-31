module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.House
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Current
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Kindled
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Dance
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Luminous

/-!
# Bridge tickets
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris

open PIT Ministry Worth Custodian Supply Filter

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Mask S} {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {h : Holders L} {r : PIT.Station I}
  {Q : Floor r h e}

open House

structure Tickets (Q : Floor r h e) (allows : Province l → Prop) : Prop where
  theatre : Theatre L
  source : ∃ B, Anchor (wing r s false) L B
  joint : ∃ B, Anchor r L B ∧
    ∀ a : ℚ, 0 < a →
    ∀ T : LongBridge.Scope (mass Ω) Ω, ∀ x, r.F.White x →
      ∀ᶠ t in T.R.U.f, ∀ j c,
        Protected r B x (glow T e Q.Z Q.year Q.W a t j c)
  switch (x y : Qty) (q : Call I) :
    q.AmberCall r (lx s) (ly s) x y →
    let A : Atlas r h := ⟨Q.D,Q.c,Q.b,Q.W⟩
    (A.fee (Q.raw false) ⟨q.delta (lx s),Slots.markers q.v (lx s),x⟩).Switches
      (A.fee (Q.raw true) ⟨q.full (ly s),Slots.markers q.m (ly s),y⟩)
      (A.fee (Q.raw true) ⟨q.earlySat (ly s),Slots.markers q.v (ly s),y⟩)
      (Salty s e.P allows)

end OAI.NumberTheory.Langlands.LatticeModifications.Iris
