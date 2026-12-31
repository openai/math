module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Reins
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit.Call
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period.Till
import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Guild
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period.Reserve
import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Salary.Margin
import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Salary.Scalar

/-!
# The bit

An opened unary till at a unary station may be used at the pricing
station. Assume the unary period agrees with the pricing station's
on that wing; this allows different station knobs, but the same
paint and booklets. We use:

* equality of ledger office cuts (by definition);
* salary scalar identity for the ray, and the quantitative large
  condition included in the rays;
* the stronger wins (written awards) from Author, allowing us to
  validate after changing station knobs, by Guild.

This proves Reins at a single pod (no caller calls or other appointments
needed here).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor

open PIT Supply Custodian Peak Wall

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}
  {s : Spire l} {Ω : Worth.Mask S} {e : Eagle s Ω}
  {I : Type} {M : Machine I} {L : Lamps M} {h : Holders L}
  {r : Roster} {B : Wall.Shape r} {v : Arena B M}

variable {Q : Floor v.wheel h e} {d : Bool}

/-- The period argument is given at any potential wing face, to state
the lemma without dependent casts. -/
theorem bit [PrintingKit] [Period.WritKit]
    (bonus : Q.Bonus) (width : ∀ i, (h i).width = Q.W)
    (k : Period.Knobs I)
    (per : ∀ G, Custodian.Period (k.turn { v.wheel with F := G }) h e.P.O)
    (rw_per : per (wing v.wheel s d).F = (Q.unary d).turn k)
    {G} (face : G = (wing v.wheel s d).F) (sl : G.slots = {s.slot d})
    (P : Counter B G)
    (π : e.P.O.Prices P) (sun : ℝ → Sun M)
    (roles : Roles I) (region : Region M) (H : G → ℚ) :
    let t := k.turn { v.wheel with F := G }
    let w : Wharf M := { st := t, roles, region }
    let a : Period.Till t ⟨L, v.mask⟩ h P := ⟨_, _, per G, π, sun⟩
    a.Opened → a.deposit.Posted → Q.Reins (v := v) π d (a.deposit.caller w H) := by
  subst G
  rw [rw_per]
  intro t w a ha hp
  have bank : (Q.unary d).Bank := ha.bank.turn (Period.Knobs.stay (wing v.wheel s d))
  have pg : π.Good := ha.tiler.toGood
  have sal : a.salary.Valid := hp.toValid
  refine {
    face := rfl
    frame := rfl
    kit := rfl
    dim := le_rfl
    prices := pg
    ink := fun _ => (ha.paint _).symm
    high := fun _ => rfl
    low := fun _ => rfl
    ray := ?_
    win := ?_
  }
  · intro b z kill g
    rcases g with ⟨m, mp, -, rfl, rfl, kill⟩
    let r := (m : ℝ) * π.depth
    have pos : 0 < r := mul_pos (by exact_mod_cast mp) pg.pos
    refine ⟨r, pos.le, a.salary.fee_scalar pg m, kill, Filter.Eventually.of_forall fun i X => ?_⟩
    refine (ha.acts r pos i X).trans ?_
    change ((h i).alpha ((h i).width * (r / Q.W))).app _ = _
    rw [← width i, mul_div_cancel₀ _ (h i).pos.ne']
  · intro x b Y z l g
    have white := sal.ledger
    exact agent_of_win bonus sl bank
      ⟨white.live_supports l, white.live_nonneg l, white.live_positive l⟩
      (sal.live l le_rfl) g

end OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor
