/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Sweep.Trace

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.SQ.Setup.Sweep.Run

open Growth NSA Tally HX HX.Obj Square Square.Curve Meter
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes DeckSums

variable {z : Station} {k : Setup z} {I : Deck} {q : Sweep k I}
variable [Soundness]

variable (u : q.Run)

def credit (i) := q.game.avg (u.tip i)
def burden (i) := q.game.avg (u.statement i)

theorem chip_nonneg (t i e) : 0 ≤ u.chip t i e := q.game.reward_nonneg ..

theorem tip_nonneg (i e) : 0 ≤ u.tip i e := by
  unfold tip; focus_sum
  exact fun _ => u.chip_nonneg ..

theorem credit_nonneg (i) : 0 ≤ u.credit i := by
  unfold credit; focus_sum
  exact u.tip_nonneg i

private theorem slot (i) :
    q.field.area (fun t => q.α i * q.game.avg (u.slip t i))
      = q.α i * u.burden i := by
  unfold burden statement
  focus_sum +swap [q.game.avg]
  intro; focus_sum; intro; rfl

private theorem accrued :
    q.tape.area u.bill =
      q.κ * k.deficit u.Z + ∑ i, q.α i * u.burden i := by
  let e t := k.debt (u.Z.cut t)
  have debt : k.deficit u.Z = q.tape.area e := by
    rw [deficit,(q.tape.box u.grid).lift q.field.le _ q.field.lo q.field.hi]
    rw [k.debt_top,k.debt_bot]; simp; rfl
  let f t i := q.α i * q.game.avg (u.slip t i)
  have : Legal f := by unfold f; legal
  have eq : q.tape.area (fun t => ∑ i, f t i) = ∑ i, q.α i * u.burden i := by
    refine Eq.trans (b := ∑ i, q.tape.area (fun t => f t i)) ?_
      (Finset.sum_congr rfl (fun i _ => u.slot i))
    focus_sum +swap [q.tape.area]
    intro; rfl
  rw [← eq,debt]
  focus_sum; intro; rfl

/-- Draw selection: minimize debit at each card. -/
def Select (d : I → q.game.D) : Prop :=
  ∀ i e, u.debit i (d i) ≤ u.debit i e

theorem select_family {B : NSA.Obj.{0}} [Testable B] (v : B → q.Run) (l : Legal v := by legal) :
    ∃ d : B → I → q.game.D, Legal d ∧ ∀ b, (v b).Select (d b) := by
  choose d h m using fun i => Legal.choose_min (J := fun _ => q.game.D)
    (f := fun b => (v b).debit i) (by legal) (by legal)
  have : Legal d := Deck.legal_pi h
  exact ⟨fun b i => d i b,by legal,fun b i => m i b⟩

variable (d : I → q.game.D)

private theorem collect (sel : u.Select d) (i) :
    u.debit i (d i) + u.credit i ≤
      u.burden i + q.r i * (k.body (q.s i) 0).vol +
        4 * q.κ * z.G.res q.A * q.μ i * q.r i := by
  unfold credit burden
  focus_sum
  exact fun e => le_trans (add_le_add (sel i e) le_rfl) (u.statement_bound i e)

omit [Soundness] in
private theorem add_ledger (k : Setup z)
    (a r μ ν w A j v c b e t p d₀ : z.G.R)
    -- w = κ
    (act : p = 2 * a * r)
    (nn : 0 ≤ a ∧ 0 ≤ r ∧ k.g.Mod a ∧ k.g.Mod r)
    (nj : 0 ≤ j ∧ 0 ≤ w * A * μ)
    (bounds : μ*ν ≤ j) (vol : v ≤ₐ[k.g.v] j)
    (col : d₀ + c ≤ b + r*v + 4*w*A*μ*r)
    (res : (a * (e-d₀)).val ≤ₐ[k.g.v] (t+a*μ*r*(w*A)).val) :
    (a * (e+c) + p*ν*μ).val ≤ₐ[k.g.v]
      (a*b + p*(2*j + 3*w*A*μ) + t).val := by
  subst p
  have ar := mul_nonneg nn.1 nn.2.1
  have change : ((a*r)*v).val ≤ₐ[k.g.v] ((a*r)*j).val := by xrtrop only [nn,vol]
  xrtrop -triggers only [change,res,
    mul_le_mul_of_nonneg_left col nn.1,mul_le_mul_of_nonneg_left bounds ar,
    mul_nonneg ar nj.1,mul_nonneg ar nj.2]

/-- Euler inequality before choosing routes. -/
theorem euler [Tight] (p : u.Paid) (sel : u.Select d) :
    (q.κ * k.deficit u.Z +
      ∑ i, q.α i * (u.expense i (d i) + u.credit i)).val ≤ₐ[k.g.v]
      (q.slack + u.trace d).val := by
  have h :
      ((∑ i, q.α i * (u.expense i (d i) + u.credit i)) + q.game.budget).val
        ≤ₐ[k.g.v] ((∑ i, q.α i * u.burden i) + q.slack + u.trace d).val := by
    unfold Game.budget slack trace
    vfocus_sum
    intro i
    exact add_ledger k (q.α i) (q.r i) (q.μ i) (q.ν i) q.κ (z.G.res q.A) (q.j i)
      (k.body (q.s i) 0).vol _ _ _ _ (q.p i) _
      rfl
      (by xrtrop only [q.α_ok i,q.r_ok i])
      (by xrtrop only [q.j_ok i,q.κ_ok,q.μ_ok i,q.span_ok])
      (q.self_le i)
      (by xrtrop only [q.j_ok i,k.body_vol_upper (q.good_f i) k.f.mod_zero])
      (u.collect d sel i) (u.restore d p i)
  have b := u.allowance p
  rw [u.accrued] at b
  xrtrop only [h,b]

end OAI.NumberTheory.RankCircuits.SQ.Setup.Sweep.Run
