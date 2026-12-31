module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Batch
import OAI.NumberTheory.Langlands.Degree.HN

/-!
# Cellulary exposed prefixes
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable [Measured C] [LengthComplete C]
variable {X : C} {l : Sleeve S X} {H : S.Horizons} {x : M.Probe l.s.slot}
variable {i : Fin l.n}

def cart (l : Sleeve S X) {i : Fin l.n} (U : l.F.Cell i) := l.s.inc.push U.val
lemma cart_mono {U V : l.F.Cell i} (h : U ≤ V) : cart l U ≤ cart l V :=
  l.s.inc.push_mono h

lemma cart_between (h : l.Lined) {U V : l.F.Cell i} {y}
    (hy : y ∈ Set.Icc (cart l U) (cart l V)) :
    ∃ z ∈ Set.Icc U V, cart l z = y := by
  let k := h.board.monic
  have a := l.s.inc.pull_mono hy.1
  have b := l.s.inc.pull_mono hy.2
  rw [cart,k.pull_push] at a b
  refine ⟨⟨_,U.lower.trans a,b.trans V.upper⟩,⟨a,b⟩, ?_⟩
  exact (l.s.inc.push_pull y).trans (inf_eq_left.mpr (hy.2.trans (l.s.inc.push_le_range _)))

omit [LengthComplete C] in
lemma cart_dist (h : l.Lined) (U V : l.F.Cell i) :
    dist (cart l U) (cart l V) = rdist U V := by
  rw [dist_eq_rdist,RankIcc.rdist_eq_val]
  simp [cart,rdist,gap,← h.board.monic.push_inf,Sb.rk_eq,(len C).sb_push_monic h.board.monic]

namespace Batch

variable (b b' : Batch l H x) {U V : l.F.Cell i}

def strike (l : Sleeve S X) (x : M.Probe l.s.slot) (i : Fin l.n) (t) :=
  M.eval (l.slope i) (M.square x) + t

def lot (t) (u : l.F.Cell i) := (b.shop i).d u - t * rk u

lemma diff (h : l.Lined) (hu : l.s.reg U.val) (hv : l.s.reg V.val) (uv : U ≤ V)
    {r} (hr : r ∈ Set.Icc U V) (fr : (b.shop i).reg r) (t) :
    ((b.ad i).deg.slice (cart_mono uv) ((b.ad i).admits hu) ((b.ad i).admits hv)).net
      (strike l x i t) ⟨cart l r, cart_mono hr.1, cart_mono hr.2⟩ =
      (↑(b.lot t r - b.lot t U) : EReal) := by
  erw [Degree.net,Degree.slice_apply,RankIcc.rk_eq]
  dsimp only
  rw [← (b.ad i).deg.coe_of_ne_bot (a := cart l r) fr,
    ← (b.ad i).deg.coe_of_ne_bot (a := cart l U) ((b.ad i).admits hu),
    ← EReal.coe_sub, ← EReal.coe_sub]
  congr 1
  simp only [cart,strike,lot,shop,Sleeve.priceH,Office.shift,Office.cell,Ad.office,RankIcc.rk_eq,
    Sb.rk_eq,(len C).sb_push_monic h.board.monic]
  ring

structure High (U V : l.F.Cell i) (t) (r : l.F.Cell i) : Prop where
  mem : r ∈ Set.Icc U V
  accepts : (b.shop i).reg r
  high : ∀ s ∈ Set.Icc U V, (b.shop i).reg s → b.lot t s ≤ b.lot t r

lemma high (h : l.Lined) (hu : l.s.reg U.val) (hv : l.s.reg V.val) (uv : U ≤ V)
    (t) : ∃ r, b.High U V t r ∧ cart l r =
      (((b.ad i).deg.slice (cart_mono uv) ((b.ad i).admits hu) ((b.ad i).admits hv)).hn.gt
        (strike l x i t)).val := by
  let D := (b.ad i).deg.slice (cart_mono uv) ((b.ad i).admits hu) ((b.ad i).admits hv)
  let k := strike l x i t
  obtain ⟨r,hr,e⟩ := cart_between h (y := (D.hn.gt k).val)
    ⟨RankIcc.lower _,RankIcc.upper _⟩
  have f : (b.ad i).deg (cart l r) ≠ ⊥ := by
    rw [e]
    exact (Degree.slice_ne_bot_iff ..).mp (D.hn_gt_ne_bot k)
  refine ⟨r,⟨hr,f,fun s hs g => ?_⟩,e⟩
  rw [← sub_le_sub_iff_right (b.lot t U), ← EReal.coe_le_coe_iff,
    ← b.diff h hu hv uv hs g, ← b.diff h hu hv uv hr f]
  refine (D.net_le_profit k _).trans ?_
  rw [← D.net_hn_gt k]
  exact le_of_eq (congrArg _ (RankIcc.ext e.symm))

lemma beacon (h : l.Lined) (hu : l.s.reg U.val) (hv : l.s.reg V.val) (uv : U ≤ V)
    {P} (pair : S.Prefix P (b.ad i).deg (b'.ad i).deg)
    (t) :
    ∃ r s, b.High U V t r ∧ b'.High U V t s ∧
      ∀ z : l.F.Cell i, P (cart l z) → ∀ ε > 0, ∃ w : l.F.Cell i, l.s.reg w.val ∧
        rdist r w ≤ rdist r z + rdist s z + ε := by
  obtain ⟨r,R,e⟩ := b.high h hu hv uv t
  obtain ⟨s,S,f⟩ := b'.high h hu hv uv t
  refine ⟨r,s,R,S,fun z hz ε he => ?_⟩
  obtain ⟨q,k,m⟩ := pair (a := cart l U) (b := cart l V) hu hv (cart_mono uv)
    ((b.ad i).admits hu) ((b.ad i).admits hv)
    ((b'.ad i).admits hu) ((b'.ad i).admits hv)
    (strike l x i t) (cart l z) hz ε he
  obtain ⟨w,-,g⟩ := cart_between h ⟨q.lower,q.upper⟩
  rw [← g] at k m
  rw [← e,← f] at m
  exact ⟨w,k,by simpa [cart_dist h] using m⟩

end Batch

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
