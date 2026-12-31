module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Bill
public import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Shift

/-!
# Upper ingredients from recipe and bill

APIs:
* ordinary duplex tests
* rider payment
* static square
* late slabs for native rider at hot fee

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bakery

open PIT Pillar Supply

variable {I σ : Type} {M : Machine I} {s : Station I} {p : Lamps M}
    {H : Type} [AddCommGroup H] {O : Orchard σ}
    {D ι : Type} [AddCommGroup D]

open Wall Filter
open scoped Topology

namespace Recipe

variable {q : Annual s p O H} (r : Recipe q D) (h : Heading D ι)

def native (w : Qty) (b : D) : O.Note :=
  ⟨r.z (s.here w) b, r.fee b⟩

structure Backed : Prop where
  rates : r.duo.Rates s h
  quote {x a} : h.live x a →
    ∀ A m, OrdMark s x A m →
      Tendsto (plateQuote s (r.duo.hi a) (r.duo.lo a) A m) s.U.f
        (𝓝 (q.income (r.aperture a) A))
  exact {x a} : h.live x a → s.pad = 0 →
    r.duo.Quote s x a (q.rate * (q.W * O.gross (r.z (s.here x) a)))
  free {x a} : r.zone x a → ∀ k, OrdFree s x (r.duo.cut a k)
  pays {y b} : r.zone y b → r.duo.Raises y b →
    ∀ k, r.duo.Pays s y b (r.duo.cut b k) k
  walks {ρ : Type} {P : Orchard ρ} {n : ℕ} {R : P.Road O} {e w b}
      {Y : Fin n → I → Tokens} {E : Battery M} {f : ∀ j, StepOp (Y j) E} :
    Team s w Y → r.Rider R e w b f →
      WalksFee s r.duo h w b f

end Recipe

namespace Bill

variable {R : Roster} {S : Wall.Shape R} {τ : Type}
    [Finite τ] {Q : Counter S τ} {v : Viewer M}
    {q : Annual s v.lamp O H} {r : Recipe q D}
    (c : Bill r Q) (h : Heading D ι)

structure Backed : Prop where
  separates {d : Fin 2 → Q.E} : Q.desk.apart (d 0) (d 1) →
    ∀ scopeY, r.office.Separates s scopeY h (fun i => c.debit (d i))
  late {n : ℕ} {w b} {Y : Fin n → I → Tokens} {E : Battery M}
      {f : ∀ j, StepOp (Y j) E} :
    q.Capped → Team s w Y → RoleSpare s.U (full Y) →
    r.Rider O.native (r.native w b) w b f →
    c.Hot w b →
    ∀ d x a, c.Safe d x a → Band.Covers h.live n (c.debit d) x a w b →
      Band.Late s (RoleSpare s.U) r.duo (c.debit d) x a b (fun j => Op.ofStep (f j))

end Bill

class Kit : Prop where
  backed {I σ : Type} {M : Machine I} {s : Station I}
      {O : Orchard σ} {H D ι : Type} [AddCommGroup H] [AddCommGroup D]
      {p : Lamps M} {q : Annual s p O H} {r : Recipe q D} {h : Heading D ι} :
    Mild s → q.Ready → r.Valid h → r.Backed h
  beam {I σ : Type} {M : Machine I} {s : Station I}
      {O : Orchard σ} {H D ι : Type} [AddCommGroup H] [AddCommGroup D]
      {v : Viewer M} {q : Annual s v.lamp O H} {r : Recipe q D} {h : Heading D ι} :
    Mild s → q.Ready → r.Valid h →
    ∀ c d t kill, r.Beam c d t kill →
      c.Pays s h r.office d kill
  bill {I σ : Type} {M : Machine I} {s : Station I}
      {O : Orchard σ} {H D ι : Type} [AddCommGroup H] [AddCommGroup D]
      {R : Roster} {S : Wall.Shape R} {τ : Type} [Finite τ]
      {v : Viewer M} {q : Annual s v.lamp O H} {r : Recipe q D} {h : Heading D ι}
      {Q : Counter S τ} {c : Bill r Q} :
    Mild s → q.Ready → r.Valid h → c.Valid h → c.Backed h

end OAI.NumberTheory.Langlands.LatticeModifications.Bakery
