module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Aura

/-! Fee formula for marked audiences. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clerk

open PIT Ministry Supply Custodian Filter
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Worth.Mask S}
  {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {r : PIT.Station I} {h : Holders L}

variable [Serre.Available.{0}]
variable {Q : Ministry.Floor r h e} {paint : Worth.Paint S r}

/-- Reading the aura bill directly at a marker's rate. -/
lemma Aura.fare {b : Batch M.N} {x m c d f j}
    (A : Aura Q paint) (B : Bank Q paint)
    (aud : Audience r x b) (badge : PIT.Badge r b m)
    (mass : Tendsto (fun i => weight M b i * r.unit m i) r.U.f (𝓝 c))
    (fund : Fund Q paint d f x j) :
    ∃ w : Pane.Law, w.ok j ∧
      (chest Q d f x b).prism.film.View (Worth.mass Ω) w ∧
      ∀ k, w.ok k → w.B k = c / Q.W * e.O.gross (paint (r.here x,k)) := by
  obtain ⟨⟨_,c',sp,fair⟩,pr,_⟩ := B.wind.swap.picked_fair aud
  obtain rfl : c = c' := tendsto_nhds_unique mass (fair m badge)
  exact A.billed sp pr fund

end OAI.NumberTheory.Langlands.LatticeModifications.Clerk
