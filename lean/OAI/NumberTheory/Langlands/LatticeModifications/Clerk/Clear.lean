module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Aura
public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Star

/-! High and low cash vault through a free lens. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clerk

open PIT Ministry Supply Custodian Filter
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Worth.Mask S}
  {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {r : PIT.Station I} {h : Holders L}

open LongBridge
variable [Serre.Available.{0}] [PrintingKit]
variable {Q : Ministry.Floor r h e} {paint : Worth.Paint S r}

lemma clear (B : Bank Q paint) (A : Aura Q paint) {x b}
    (aud : Audience r x b) (d : Bool) :
    (chest Q d 0 x b).vault.cut r.U b false = ⊤ ∧
      (chest Q d 0 x b).vault.cut r.U b true = (dial Q).slab _ Q.W := by
  have st := (A.live aud d .zero).stable
  obtain ⟨_,_,v⟩ := (B.wind.swap.picked aud).1
  have z := B.famous v
  have m : (chest Q d 0 x b).cabin.prism.m = ⊤ :=
    (z.get .zero).trans z.screens_zero
  have t : (chest Q d 0 x b).cabin.top = ⊤ := by
    rw [Cabin.top,m,Mor.push_top]
    exact st.iso.epic.range
  rw [← st.high,← st.low,Cabin.tail,t,Mor.push_top]
  exact ⟨rfl,rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Clerk
