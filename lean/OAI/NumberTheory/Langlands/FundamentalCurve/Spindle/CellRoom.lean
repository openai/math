module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Cell
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Office
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Pair
import OAI.NumberTheory.Langlands.RelA.Rank

/-!
# Link cell profiles to room intervals
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open scoped Ac
open Var Mirror
variable {C : Ac.{0}} [Abel C] {X Y : C}

/-- The interval on the output side of a cell. -/
abbrev Belt (D : Sb Y) := RankIcc (bot_le (a := D))

namespace Belt

variable {R : RelA X Y} {D : Sb Y}

lemma ranks [Measured C] (x : Belt D) : rk x = rk x.val := by
  rw [RankIcc.rk_eq, show rk (⊥ : Sb Y) = 0 from (len C).sb_bot _, sub_zero]

lemma ret (h : R.mulVal = ⊥) (e : R.range = D) (x : Belt D) :
    R.push (R.pull x.val) = x.val := by
  rw [RelA.push_pull,e,h,sup_bot_eq,inf_eq_left.mpr x.upper]

lemma le (h : R.mulVal = ⊥) (e : R.range = D) (x y : Belt D) :
    R.pull x.val ≤ R.pull y.val ↔ x ≤ y := by
  refine ⟨fun k => ?_, fun k => R.flip.push_mono k⟩
  rw [RankIcc.le_def, ← ret h e x, ← ret h e y]
  exact R.push_mono k

lemma onto (e : R.range = D) (a : Sb X) (l : R.ker ≤ a) (u : a ≤ R.dom) :
    ∃ x : Belt D, R.pull x.val = a :=
  ⟨⟨R.push a, bot_le,(R.push_le_range _).trans e.le⟩, by
    change R.pull (R.push a) = _
    rw [RelA.pull_push, inf_eq_left.mpr u,sup_eq_left.mpr l]⟩

lemma size [Measured C] (h : R.mulVal = ⊥) (e : R.range = D) (x : Belt D) :
    rk (R.pull x.val) - rk R.ker = rk x := by
  have k := R.flip.len_push (len C) x.val
  rw [RelA.ker_flip,h,bot_inf_eq,Length.sb_bot,add_zero,
    RelA.dom_flip,e,inf_eq_right.mpr x.upper] at k
  rw [ranks]
  exact sub_eq_iff_eq_add.mpr k

end Belt

variable {M : ModeAlg} {N : Ac.{0}} [Tensor N] [Tensor C]
variable {S : Stage M N C}

/-- Scalar price profile on a cell output. -/
def cellPrice (s : Sheet S X) (R : RelA X Y) (D : Sb Y) (P : M.Sq s.slot) :
    Office (Belt D) :=
  ⟨fun x => s.reg (R.pull x.val), fun x => M.eval (feeCell s R x.val) P⟩

def roomPrice {w : Ctx Noise} {E : N} {a b : Sb (S.room w E)}
    (h : a ≤ b) (P : M.Sq w.pos) : Office (RankIcc h) :=
  ⟨fun x => S.Regular w E x.val, fun x => S.d P x.val - S.d P a⟩

variable {s : Sheet S X} {R R' : RelA X Y} {D : Sb Y}
variable {a b : Sb (S.room s.w s.E)}

variable [Abel N] [Measured N] [Measured C] [TensorMeasured C] [Booth S]

lemma ContainsCell.room (c : ContainsCell s R' R) (hs : Board s)
    (e : R'.range = D) (l : s.inc.push R.ker = a) (u : s.inc.push R.dom = b)
    (h : a ≤ b) (P : M.Sq s.slot) :
    ∃ f, (cellPrice s R' D P).Link (roomPrice h P) f ∧
      ∀ x, (f x).val = s.inc.push (R.pull x.val) := by
  subst a b
  have er := c.range.trans e
  let f (x : Belt D) : RankIcc h :=
    ⟨s.inc.push (R.pull x.val), s.inc.push_mono (R.flip.mulVal_le_push _),
      s.inc.push_mono (R.flip.push_le_range _)⟩
  refine ⟨f, ⟨?_, ?_, ?_, ?_, ?_⟩, fun _ => rfl⟩
  · intro y
    let z := s.inc.pull y.val
    have j : s.inc.push z = y.val := by
      rw [Mor.push_pull]
      exact inf_eq_left.mpr (y.upper.trans (s.inc.push_le_range _))
    obtain ⟨x, hx⟩ := Belt.onto er z
      (hs.monic.push_le_push.mp (j.symm ▸ y.lower))
      (hs.monic.push_le_push.mp (j.symm ▸ y.upper))
    exact ⟨x, RankIcc.ext ((congrArg s.inc.push hx).trans j)⟩
  · intro x y
    exact hs.monic.push_le_push.trans (Belt.le c.small.single er x y)
  · intro x
    change rk (s.inc.push (R.pull x.val)) - _ = _
    rw [hs.rkPush,hs.rkPush,Belt.size c.small.single er x]
  · intro x; exact c.reg hs _
  · intro x hx
    change _ = M.eval (feeCell s R' x.val) P
    rw [← c.fee hs ((c.reg hs _).mpr hx), feeCell, M.sub_eval]
    rfl

lemma Cell.room (c : Cell s R) (hs : Board s) (e : R.range = D)
    (P : M.Sq s.slot) :
    ∃ f, (cellPrice s R D P).Link (roomPrice (s.inc.push_mono R.ker_le_dom) P) f ∧
      ∀ x, (f x).val = s.inc.push (R.pull x.val) :=
  ContainsCell.room ⟨c,c,le_rfl,rfl,rfl⟩ hs e rfl rfl _ P

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
