module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Bank
public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Enable
public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Buyer

/-!
# Wheel displays at floor level
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clerk

open PIT Ministry Supply Custodian Filter
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Worth.Mask S}
  {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {r : PIT.Station I} {h : Holders L}

variable (Q : Ministry.Floor r h e)

def window : Desk r.U h s.Pair := desk Q.Z Q.D Q.W

theorem window_plate (a : s.Pair → ℝ) : (window Q).plate a = Q.screen a := rfl

namespace Bank

variable {Q}
variable [PrintingKit] [Serre.Available.{0}] {paint : Worth.Paint S r}
  (B : Bank Q paint)
include B

theorem listens {a : Client M} (buy : Buyer r a.A)
    {c : ℝ} (t : Tendsto ((window Q).share a) r.U.f (𝓝 c)) :
    (window Q).Listens a c :=
  desk_listens B.basic.printing B.basic.imprint B.basic.valid B.bound buy t

theorem listens_speaking {a : Client M} {x m c} (v : Speaking r x a m c) :
    (window Q).Listens a (c / Q.W) :=
  B.listens (buyer_ord v.ord) <| (v.mass.div_const Q.W).congr'
    (desk_share (x := a) B.basic.printing B.basic.imprint (PaidPage.ord v.ord)).symm

end Bank

lemma Speaking.nonneg {x : Qty} {a : Client M} {m c} (z : Speaking r x a m c) : 0 ≤ c :=
  ge_of_tendsto z.mass (.of_forall fun i =>
    mul_nonneg ((M.bench i).rank_nonneg _) ((r.s i).unit_pos _).le)

lemma speak {x : Qty} {A m} (z : OrdMark r x A m)
    {c : ℝ} (hc : 0 ≤ c) : ∃ E : Battery M, Speaking r x ⟨A,E⟩ m c := by
  have hp (i : I) : 0 < r.unit m i := (r.s i).unit_pos _
  choose E he using fun i =>
    (M.bench i).has_rank (c / r.unit m i) (div_nonneg hc (hp i).le)
  refine ⟨E,z,tendsto_const_nhds.congr (fun i => ?_)⟩
  rw [he,div_mul_cancel₀ _ (hp i).ne']

end OAI.NumberTheory.Langlands.LatticeModifications.Clerk
