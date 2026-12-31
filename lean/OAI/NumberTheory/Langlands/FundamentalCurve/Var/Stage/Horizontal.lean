module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stage.Laws
public import OAI.NumberTheory.Langlands.Degree.DegreeSlice
public import OAI.NumberTheory.Langlands.CutTilt
public import OAI.NumberTheory.Langlands.Degree.HNDefs

/-!
# Horizontal interface for a variation stage

A horizontal *degree* is a scalar degree allowed to see all subobjects.
The stage comes with possibly many horizontal degrees at each probe on
each room. The pressure against regular charges in any regular interval
is nevertheless the same across all these degrees. It need not be the
vertical pressure.

Some chosen pairs of horizontal degrees have the *prefix property*.
In a regular interval, if their strict prefixes happen to agree and be
clear, then they are visible (belong to the closure of regular cuts).
There is even a quantitative bound (see `Prefix`).
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac
namespace Stage

variable {M : ModeAlg} {N C : Ac.{0}}
variable [Tensor N] [Abel C] [Tensor C] (S : Stage M N C)
variable [Measured C]

/-- Candidate for a horizontal degree. -/
abbrev Deg (w : Ctx Noise) (E : N) :=
  Degree (Sb (S.room w E))

variable {S}
variable [LengthComplete C]

/-- Collection of designated horizontal degrees at each probe, with a
strengthening of semistability (sector estimates) and a uniqueness law. -/
structure Horizons (S : Stage M N C) where
  Here : {w : Ctx Noise} → {E : N} → M.Probe w.pos → S.Deg w E → Prop
  total (w E) (x : M.Probe w.pos) : ∃ h : S.Deg w E, Here x h
  semistable {w E x} {h : S.Deg w E} : Here x h → ∀ U, h U ≤ 0
  agree {w E x} {h : S.Deg w E} : Here x h → ∀ {U}, S.Regular w E U →
    h U = S.d (M.square x) U
  sector {w E x} {h : S.Deg w E} : Here x h →
    ∀ {ι : Type} (r : Roster w E ι) (i : ι) {U}, U ≤ S.sector r i →
      h U ≤ ↑(rk U * M.eval ((r.mat i).mean M) (M.square x))
  pressure {w E x} {h k : S.Deg w E} : Here x h → Here x k →
    ∀ {a b}, S.Regular w E a → S.Regular w E b → ∀ (hab : a ≤ b)
      (J : CutTilt (RankIcc hab)), (∀ j ∈ J, S.Regular w E j.2.val) →
      ∀ ha hb ka kb t,
        (h.slice hab ha hb + J.degree).profit t = (k.slice hab ka kb + J.degree).profit t

/-- Pairwise prefix condition relative to clear cuts.

Here `h,h'` will be designated degrees at a common probe. Unlike
regular endpoints there is no requirement that the clear cut belong
to the interval.
-/
def Prefix {w : Ctx Noise} {E : N} (clear : Sb (S.room w E) → Prop)
    (h h' : S.Deg w E) : Prop :=
  ∀ {a b}, S.Regular w E a → S.Regular w E b → ∀ (hab : a ≤ b)
    ha hb ha' hb' (t : ℝ) (z : Sb (S.room w E)), clear z →
    ∀ ε : ℝ, 0 < ε →
    let x := ((h.slice hab ha hb).hn.gt t).val
    let y := ((h'.slice hab ha' hb').hn.gt t).val
    ∃ r : RankIcc hab, S.Regular w E r.val ∧
      dist x r.val ≤ dist x z + dist y z + ε

end Stage
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
