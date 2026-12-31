module

public import OAI.NumberTheory.Langlands.LatticeModifications.WageCore
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Plate
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lighting
public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Raft
public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Grant
public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Loft
import OAI.NumberTheory.Langlands.LatticeModifications.RunCost
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Cuts
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ConeCost
import OAI.NumberTheory.Langlands.LatticeModifications.Sticky
import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Late

/-! Cost of a blended button in the unit gauge. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clerk

open PIT Mirror
open scoped Ac

variable {B : Bench} {p : Lamp B} {X Y Z : B.N}

/-- Cost of sending, paid in ν. -/
def bid (A : p.Cut X) (f : Mor X Z) (U : p.Cut Z) : ℝ :=
  p.ν (((p.eval.map f).push A).defect U)

variable (lit : p.Lit)

private lemma priced (A : p.Cut X) (f : Mor X Z) (U : p.Cut Z) :
    len _ (((p.eval.map f).push A).defect U) = lit.palet.cost A f U := by
  erw [Lamp.len_defect, Palet.cost_map]
  rfl

variable (good : p.Good)
include good

/-- Decompose as a difference of length fees: the resonance
correction term is the fee starting from τ-push. -/
lemma charge (A : p.Cut X) (f : Mor (X ⊗ₒ Y) Z) (U : p.Cut Z) (x : Spigot Y) :
    bid (p.wr A _) (Palet.plug x.val f) (p.wr U _) =
      p.factor * (lit.palet.fee x A f U -
        lit.palet.fee x ((p.τ.app _).push A) f U) := by
  have nat {X Y : p.C} (f : Mor X Y) : f ≫ₐ p.τ.app Y = p.τ.app X ≫ₐ f :=
    p.τ.natural f
  rw [bid, Lamp.ν_defect, ← Mor.seq_push]
  erw [nat, Mor.seq_push]
  rw [good.wr, ← good.bright.wr_push]
  rw [priced lit, priced lit]
  rfl

include lit

/-- Cost on a mixer edge is exactly that on
the isolated button, via RunCost on both length terms. -/
lemma blend {ι : Type} {Y : ι → B.N} {b : Mixer Y} {x : ∀ i, Spigot (Y i)}
    (run : b.Runs B.rank x) (i) (A : p.Cut X) (f : Mor (X ⊗ₒ Y i) Z) (U : p.Cut Z) :
    bid (p.wr A _) (Palet.plug (b.send i) f) (p.wr U _) =
      bid (p.wr A _) (Palet.plug (x i).val f) (p.wr U _) := by
  let y : Spigot (Y i) := ⟨_, b.send i⟩
  have c (s : p.Cut X) : lit.palet.fee y s f U = lit.palet.fee (x i) s f U :=
    Mixer.Runs.cost (G := lit.palet) run i s f U
  refine (charge lit good A f U y).trans ?_
  erw [c, c]
  exact (charge lit good A f U (x i)).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Clerk

/-!
# Using pavement

At an edge of a token cube, pawn the mover to send toll cuts and
all sufficiently late coupon cuts. No plate stability needed here.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clerk

open PIT Ministry Supply Custodian Filter
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Worth.Mask S}
  {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {r : PIT.Station I} {h : Holders L}

variable [Serre.Available.{0}]
variable {Q : Ministry.Floor r h e} {paint : Worth.Paint S r}

open Pillar

namespace Grant

variable {offers} (R : Grant Q paint offers)

lemma lamp_good (R : Grant Q paint offers) (i) : (L i).Good :=
  (R.aboard.full _).toGood

variable {G : Battery M} {m} {c} (sale : Sale r G m c)
variable {D : ℕ} {Y : Fin D → I → Tokens} {E : Battery M}
variable {o : ∀ i, StepOp (Y i) E} {btn : ∀ i, Button M (Y i)}
variable (play : Plays r o btn)
variable {x z : Qty} {A B} (a : OrdMark r x A m) (b : OrdMark r z B m)
variable {i : Fin D} (next : Annual.Later r A (Y i) B m)

include R sale play a b next

/-- Stages on button stamps yields exact sending after loft. -/
lemma paves {u v : s.Pair → ℝ} (paved : Q.Stages (btn i) u v) :
    (haul L r G (o i) A B).push (heard r (rider G E A) (Q.screen u)) ≤
      heard r (rider G E B) (Q.screen v) := by
  rw [← loft_push r G R.lamp_good, ← loft_heard r G R.lamp_good]
  apply sale.le R.lamp_good
  have le := (paved a b next).1
  unfold Ble PIT.Small at le ⊢
  refine le.congr' ?_
  filter_upwards [play] with t h
  exact congrArg (· / _) (blend (Q.lit t) (R.lamp_good t) h i
    ((Q.screen u).cut t (A t))
    ((M.book t).mul (A t) (Y i t) (B t))
    ((Q.screen v).cut t (B t))).symm

/-- Thus along each payable chipped edge send both
toll and deadline cuts, at all fixed apertures. -/
lemma paddle {d δ f g}
    (agent : Q.Agent d (btn i) δ g)
    (hf : e.P.O.Valid f) (hs : e.P.O.Valid (f + g)) :
    Paddles Q d f (f + g) (haul L r G (o i) A B) where
  toll := R.paves sale play a b next (R.funded.paved.toll d agent hf)
  deadlines {j} hj := by
    have v := R.bank.basic.eagle
    have high := R.funded.paved.coupon d δ agent.valid hj
      (v.via_valid d hf) (v.via_valid d hs)
    have sum :
        addC (e.via d f) Q.W + e.via d g = addC (e.via d (f + g)) Q.W :=
      funext fun _ => add_right_comm ..
    have hW := R.bank.basic.imprint.pos.le
    have low := R.funded.paved.coupon d δ agent.valid hj
      ((v.via_valid d hf).shift v.usable.sound hW)
      (sum.symm ▸ (v.via_valid d hs).shift v.usable.sound hW)
    rw [sum] at low
    filter_upwards [(seasons j).eventually (high.and low)] with n h K k
    cases k
    · exact R.paves sale play a b next (h.1 K _ _ agent)
    · exact R.paves sale play a b next (h.2 K _ _ agent)

end Grant
end OAI.NumberTheory.Langlands.LatticeModifications.Clerk
