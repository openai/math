module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Cart.CartAligned
public import OAI.NumberTheory.Langlands.Active.Rote
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Production
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Licensed
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Hedge.Voice
public import OAI.NumberTheory.Langlands.LatticeModifications.Festive

/-!
# Regalia at rank stations

Interface over an actor cart. Each station exhibits a binding
(aligned with the cart). Annual stock arrows are admissible.
We want this interface to imply lit performance on seal sections
at such stations.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open DG PIT

variable {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
    {I D ι : Type}

namespace Bench.Cart

structure Regalia {A : Ac.{0}} [Tensor A] [Abel A] [Measured A]
    {B : I → Bench} (k : Cart B N)
    {W : ∀ i, Stock A (B i).S} (l : Binding B W) (r : TFun N A) : Prop where
  measured (i) : (W i).F.Scales 1
  sound (i) : (W i).Sound
  aligned : k.Aligned l r.toAF
  rote (i) : (W i).A.Rote r

end Bench.Cart

namespace PIT.Folio

variable [AddCommGroup D] {M : Machine I} (F : Folio M D ι)
    (k : Bench.Cart M.bench N)

structure Patron (L : Lab ι) (m : Seal.Mode)
    (e : Performance ((F.bill.scene L).sec m).C N) : Prop where
  open' : F.Open
  carnival : (F.bill.scene L).Carnival m (open'.clear.cart F.eff k) e
  voice : F.hedge.Voice ((F.bill.scene L).gen m).trace
  staffed : ((F.bill.scene L).sec m).Staffed


variable [Serre.Available.{0}]

/-- Liner satisfying the track laws (in split regime). -/
def Lined (s : F.Setting) :=
  (∀ {x y : s.E} (i : Mor x y), i.Monic → i.SplitMono) →
  ∃ n : F.Liner s, n.Tracks

/-- Regalia in usable regime. -/
structure Costumed (L : Lab ι) : Prop where
  open' : F.Open
  production : ∃ b, F.bill.Production L b
  rank : ∃ (A : Ac.{0}) (_ : Tensor A) (_ : Abel A) (_ : Measured A) (_ : TensorMeasured A)
    (W : ∀ i, Stock A (M.bench i).S) (l : Bench.Binding M.bench W) (r : TFun N A),
    k.Regalia l r ∧ F.Lined (l.setting F.U)

end PIT.Folio

/-- Activation seam for harnesses, suppressing details of actors
more general than the cart. -/
class RegaliaLaw (N : Ac.{0}) [Tensor N] [Abel N] [Measured N] : Prop where
  patron {I D ι : Type} [AddCommGroup D] {M : Machine I} {F : Folio M D ι}
    [Serre.Available.{0}] [F.U.CI]
    {k : Bench.Cart M.bench N} {L : Lab ι} :
    F.Costumed k L → ∀ m, ∃ e, F.Patron k L m e

end OAI.NumberTheory.Langlands.LatticeModifications
