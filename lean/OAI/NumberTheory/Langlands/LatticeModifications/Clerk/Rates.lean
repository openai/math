module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Chop

/-! Speaking publicly at each Era price. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clerk

open PIT Ministry Supply Custodian Filter
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Worth.Mask S}
  {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {r : PIT.Station I} {h : Holders L}


open Epic.Crate Pillar

variable [Serre.Available.{0}]

variable (Q : Ministry.Floor r h e)

abbrev raw (a : Client M) := (window Q).reg a

/-- Customer at the window with displayed fame, measured in
price units. -/
structure Fly (a : Client M) (m : ℝ) : Prop where
  famous : (window Q).Famous a m
  buyer : Buyer r a.A

namespace Fly

variable {Q} {a : Client M} {m : ℝ} (z : Fly Q a m) {f g : s.Pair → ℝ}
include z

omit [Serre.Available] in
lemma nonneg : 0 ≤ m := z.famous.toListens.nonneg

lemma quote (hf : SmallFee f) (hg : SmallFee g) :
    Tendsto (fun i => m * (raw Q a i).crate.penalty f g) r.U.f
      (𝓝 (gap (cut Q a f) (cut Q a g))) := by
  rw [z.famous.penalty hf hg]
  exact ((z.famous.toListens.cost_tendsto (hf.sup hg)).sub
    (z.famous.toListens.cost_tendsto hf)).const_mul _

lemma rate (hf : SmallFee f) :
    Tendsto (fun i => m * (window Q).cost a f i) r.U.f
      (𝓝 (gap (head Q a) (cut Q a f))) := by
  rw [z.famous.expense hf]
  exact (z.famous.toListens.cost_tendsto hf).const_mul _

lemma gain (hf : SmallFee f) (hg : SmallFee g) :
    Tendsto (fun i => m * (raw Q a i).gain f g) r.U.f
      (𝓝 (gap (head Q a) (cut Q a g) - gap (head Q a) (cut Q a f))) :=
  ((z.rate hg).sub (z.rate hf)).congr (fun _ => (mul_sub ..).symm)

lemma common_le (hf : SmallFee f) (hg : SmallFee g)
    (x : ∀ᶠ i in r.U.f, ∃ E, (raw Q a i).Full f E ∧ (raw Q a i).Full g E) :
    cut Q a f ≤ cut Q a g := by
  apply gap_eq_zero.mp
  refine tendsto_nhds_unique (z.quote hf hg) (tendsto_const_nhds.congr' ?_)
  filter_upwards [x,z.famous.uses.room hf,z.famous.uses.room hg,z.famous.uses.fiscal]
    with i hx hi hj hz
  obtain ⟨_,hr⟩ := hz
  obtain ⟨_,u,v⟩ := hx
  rw [(Full.below_iff u v hr.special.healthy hi hj).mp, mul_zero]
  simp only [Below,Limit,gap_self,zero_div]
  exact tendsto_const_nhds

lemma common (hf : SmallFee f) (hg : SmallFee g)
    (x : ∀ᶠ i in r.U.f, ∃ E, (raw Q a i).Full f E ∧ (raw Q a i).Full g E) :
    cut Q a f = cut Q a g :=
  le_antisymm (z.common_le hf hg x)
    (z.common_le hg hf (x.mono fun _ => Exists.imp fun _ => And.symm))

end Fly

variable [PrintingKit] {Q} {paint : Worth.Paint S r}

lemma Bank.fly (B : Bank Q paint) {a : Client M} {x m c}
    (y : Speaking r x a m c) : Fly Q a (c/Q.W) :=
  ⟨B.famous y,buyer_ord y.ord⟩

lemma Bank.flight (B : Bank Q paint) {A} (y : Buyer r A) {m : ℝ} (hm : 0 ≤ m) :
    ∃ E, Fly Q ⟨A,E⟩ m := by
  obtain ⟨E,h⟩ := (window Q).ticket A hm
  exact ⟨E,⟨B.listens y h,B.wind.dial_valid⟩,y⟩

lemma Bank.go {a : Client M} {m} (B : Bank Q paint) (y : Fly Q a m) :
    ∀ᶠ i in r.U.f, Worth.ok r Q.D i (a.A i).pay :=
  B.basic.printing.page y.buyer.toPlainPage

end OAI.NumberTheory.Langlands.LatticeModifications.Clerk
