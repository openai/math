module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Increment

/-!
Holding another lease beside a new desk
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac
open Ranked
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {X E F G H I J K : N}

open Wings
variable {M : ModeAlg} {D : Arc M N} {V : Voice D}
variable {m n : Machine D.P}

lemma match_lid {a : Sb X} {R : Sb (X ⊗ₒ I)} {f : Mor I J} (h : Head a R f) (E) :
    matchin R (lid a E) = sail R E := by
  rw [matchin,lid_wing, inf_of_le_left (h.sail_le _)]

namespace Desk
variable {R : Sb (n.amb ⊗ₒ I)} {S : Sb (n.amb ⊗ₒ J)} {f : Mor I H} {g : Mor J K}

/-- The toll at (1,s) for any target is exactly the rank loss wrt S. -/
def Applied (d : Desk V n) (s : ℝ) (S : Sb (n.amb ⊗ₒ J)) :=
  ∀ {E} (U : Sb (n.amb ⊗ₒ E)), D.Scope n U → d.fee 1 s U = loss S U

variable {d : Desk V n} {s : ℝ} (h : d.Applied s S)
  (p : Head (D.S.rel n) R f)
include h p

lemma Applied.loss_both (U : Sb (n.amb ⊗ₒ E)) :
    loss (both R S) U = loss R U + d.fee 1 s (matchin R U) := by
  rw [h (matchin R U) (inf_le_left.trans (p.sail_le E)), loss, match_assoc, loss, loss]; ring

lemma Applied.free {f' : Mor (I ⊗ₒ J) G} (q : Head (D.S.rel n) (both R S) f') (E) :
    d.fee 1 s (sail R E) = 0 := by
  have e := h.loss_both p (lid (D.S.rel n) E)
  rw [loss, loss, match_lid p, match_lid q, sail_rank,sail_rank,p.rank,q.rank] at e
  linarith
end Desk

/-- Accumulated inequality with length factor L, step count c,
low parameter h, loss b, summed high H and low l. -/
def Acc (L h c b l k : ℝ) :=
  0 ≤ b ∧ l ≤ b + c*h*b ∧ b ≤ l + L*(k-l) + c*h*b

lemma Acc.add {L h c b l k L' b' l' k' : ℝ}
    (a : Acc L h c b l k) (hc : 0 ≤ c) (hp : 0 ≤ h)
    (hl : L' ≤ L) (pb : 0 ≤ b') (pl : l' ≤ k')
    (d : b' ∈ Set.Icc (l' - h*b) (l' + L'*(k'-l') + h*b)) :
    Acc L h (c+1) (b+b') (l+l') (k+k') := by
  obtain ⟨ha,hh,hh'⟩ := a
  have nn : 0 ≤ (c+1)*h*b' := by positivity
  exact ⟨add_nonneg ha pb, by linarith only [d.1, hh, nn], by
    linarith only [d.2, hh', nn, mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr pl)]⟩

lemma Acc.single {L h b l : ℝ} (hL : 1 ≤ L) (ph : 0 ≤ h)
    (pb : 0 ≤ b) (pl : l ≤ b) : Acc L h 1 b l b := by
  have e := le_mul_of_one_le_left (sub_nonneg.mpr pl) hL
  exact ⟨pb, by nlinarith, by nlinarith⟩

lemma Acc.scale {L h c b l k : ℝ}
    (a : Acc L h c b l k) {t} (ht : 0 ≤ t) :
    Acc L h c (b*t) (l*t) (k*t) := by
  refine ⟨mul_nonneg a.1 ht, ?_, ?_⟩
  · linarith only [mul_le_mul_of_nonneg_right a.2.1 ht]
  · linarith only [mul_le_mul_of_nonneg_right a.2.2 ht]

namespace Desk

lemma Applied.acc {d : Desk V n} {s : ℝ} {S : Sb (n.amb ⊗ₒ J)} (ap : d.Applied s S)
    {R : Sb (n.amb ⊗ₒ I)} {f : Mor I H} {f' : Mor (I ⊗ₒ J) G}
    (p : Head (D.S.rel n) R f) (q : Head (D.S.rel n) (both R S) f')
    {U : Sb (n.amb ⊗ₒ E)} (hu : D.Scope n U)
    {h L c l k : ℝ} (ph : 0 ≤ h) (ph1 : h ≤ 1) (ps : h ≤ s)
    (hc : 0 ≤ c) (hl : len N I ≤ L)
    (a : Acc L h c (loss R U) l k) :
    Acc L h (c+1) (loss (both R S) U) (l+d.fee h h U) (k+d.fee 1 s U) := by
  rw [ap.loss_both p]
  exact a.add hc ph hl (d.nonneg (inf_le_left.trans (p.sail_le _)) zero_le_one (ph.trans ps))
    (d.mono hu (add_nonneg ph ph) ph1 ps)
    (d.increment p hu ph ph1 ps (ap.free p q _))

end Desk
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
