module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Azimuth.Bins
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Mismatch
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.FairOps
import OAI.NumberTheory.Langlands.FinLaw.Condition

/-!
# Probability of straddling a bin boundary
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

namespace Azimuth

open FinLaw
variable {n b : ℕ} (p : Azimuth n)

private def rate (p : Azimuth n) (b : ℕ) (z) :=
  mismatch (fun x => p.bin b (x*z)) (p.bin b)

private lemma rate_tick (hb : b ≤ n) :
    p.rate b p.step ≤ 1 / (2:ℝ)^(n-b) := by
  obtain ⟨a,h⟩ := p.tick hb
  have e := Fair.snd.comp (Fair.equiv (p.layout hb))
  refine le_trans (b := (unif _).prob {a}) ?_ ?_
  · rw [← e, prob_map]
    exact prob_mono _ (fun x => h x)
  · rw [prob_unif]; simp

private lemma rate_pair (z y : Loop n) :
    mismatch (fun x => p.bin b (x*z)) (fun x => p.bin b (x*y)) = p.rate b (z/y) := by
  symm
  rw [rate, ← mismatch_comp _ _ (Fair.equiv (Equiv.mulRight y))]
  simp [mul_assoc]

private lemma rate_walk (hb : b ≤ n) (j : ℕ) :
    p.rate b (p.step^j) ≤ j / (2:ℝ)^(n-b) := by
  induction j with
  | zero => simp [rate, mismatch_self]
  | succ j ih =>
    refine (mismatch_triangle _ (fun x => p.bin b (x*p.step^j)) _).trans ?_
    rw [rate_pair,pow_succ',mul_div_cancel_right,Nat.cast_succ,add_comm (j:ℝ),add_div]
    exact add_le_add (p.rate_tick hb) ih

lemma bin_mismatch (hb : b ≤ n) (z y : Loop n) :
    mismatch (fun x => p.bin b (x*z)) (fun x => p.bin b (x*y)) ≤
      2^b * dist (p.pos z) (p.pos y) := by
  obtain ⟨j,e,hj⟩ := p.walk (z/y)
  refine le_trans (b := j / (2:ℝ)^(n-b)) ?_ ?_
  · rcases e with e|e
    · rw [rate_pair,e]
      exact p.rate_walk hb j
    · rw [mismatch_comm,rate_pair,← inv_div, e]
      exact p.rate_walk hb j
  · rw [div_le_iff₀ (by positivity), mul_right_comm, ← pow_add, Nat.add_sub_of_le hb,
      dist_eq]
    exact hj

lemma bit_mismatch (p : Azimuth (n+1)) (hb : b ≤ n) (z y : Loop (n+1)) :
    mismatch (fun x => p.bin b (z.bit x)) (fun x => p.bin b (y.bit x)) ≤
      2^b * dist (p.pos z) (p.pos y) := by
  apply le_trans _ (p.bin_mismatch (hb.trans n.le_succ) z y)
  rw [mismatch,mismatch,prob_unif,prob_unif]
  rw [show Nat.card (Bool × Loop n) = Nat.card (Loop (n+1)) by simp [pow_succ']]
  gcongr
  let s : Set (Bool × Loop n) := {x | p.bin b (z.bit x) ≠ p.bin b (y.bit x)}
  have fst (x : s) : x.val.1 = true := by
    have hx : p.bin b (z.bit x.val) ≠ p.bin b (y.bit x.val) := x.property
    by_contra h
    simp [Loop.bit,h] at hx
  refine Nat.card_le_card_of_injective (fun x : s => ⟨Loop.up x.val.2, ?_⟩) ?_
  · have hx : p.bin b (z.bit x.val) ≠ p.bin b (y.bit x.val) := x.property
    simpa [Loop.bit,fst x] using hx
  intro x y h
  exact Subtype.ext (Prod.ext ((fst x).trans (fst y).symm)
    (Loop.inc_inj _ (Subtype.mk.inj h)))
end Azimuth
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
