module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Kin
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Stamp
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.CapacityBundle
public import OAI.NumberTheory.Langlands.Degree.HN

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Panel.CostTensor

/-!
# Winning cuts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac
open ArithmeticIntersections FundamentalCurve

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {A : T.Atlas}
  (r : Reed A) {X : B.R.N}

/-- In a native slot at some finite stage. -/
def Ready (x : r.Pan X) : Prop :=
  ∃ q p, r.Paired r q ⊤ p x x

theorem rk_pred (d : (duo T).pred X) : rk (r.M.cut d) = rk d :=
  r.M.emb.rk_app d

section

variable {r} {x y : r.Pan X} {q : LieQuotient T.K}

theorem Paired.ready {s : Reed A} {y : s.Pan X} {G p}
    (h : r.Paired s q G p x y) : r.Ready x :=
  ⟨_,_,h.refl.mono le_rfl le_top⟩

namespace Ready

theorem fits (hx : r.Ready x) : ∃ p, r.Fits p x :=
  let ⟨_,_,h⟩ := hx
  ⟨_,h.fits⟩

theorem woven (hx : r.Ready x) : r.Woven x :=
  let ⟨_,h⟩ := hx.fits; h.woven

theorem bound (hx : r.Ready x) : x.Bound :=
  let ⟨_,h⟩ := hx.fits; h.bound

theorem both (hx : r.Ready x) (hy : r.Ready y) :
    ∃ q p, r.Paired r q ⊤ p x x ∧ r.Paired r q ⊤ p y y := by
  obtain ⟨q,p,hx⟩ := hx
  obtain ⟨q',p',hy⟩ := hy
  have x' := hx.mono (le_sup_left (b := q')) le_rfl
  have y' := hy.mono (le_sup_right (a := q)) le_rfl
  have n := x'.native.sup y'.native
  exact ⟨_,_,x'.widen n le_sup_left,y'.widen n le_sup_right⟩

theorem inf (hx : r.Ready x) (hy : r.Ready y) : r.Ready (x ⊓ y) :=
  let ⟨_,_,h,k⟩ := hx.both hy; (h.inf k).ready

theorem sup (hx : r.Ready x) (hy : r.Ready y) : r.Ready (x ⊔ y) :=
  let ⟨_,_,h,k⟩ := hx.both hy; (h.sup k.kin).ready

end Ready

variable (r) in
theorem ready_slot [r.M.R.IsDense] {p : Profile T.K} (hp : Native q p) (X) :
    r.Ready (r.slot p X) :=
  (r.paired_slot r ⊤ hp X).ready

end

variable [r.M.R.Coherent]

abbrev bud (x : r.Pan X) (t : ℝ) :=
  x.bundle.degree.profit (-t)

/-- A product witness optimizing the panel's capacity. -/
abbrev Win (x : r.Pan X) (t : ℝ) (d : (duo T).pred X) :=
  x.bundle.degree.IsOpt (-t) (r.M.cut d)

class Fledged [A.Valid] : Prop where
  upper {X : B.R.N} {x : r.Pan X} (hx : r.Ready x) {w : NNReal} (hw : (0 : ℝ) < w) :
    rk (r.stamp w x) ≤ r.bud x w
  ge {X : B.R.N} {x : r.Pan X} (hx : r.Ready x) (t : ℝ) :
    x.bundle.degree.hn.ge t ∈ Set.range r.M.cut
  gt {X : B.R.N} {x : r.Pan X} (hx : r.Ready x) (t : ℝ) :
    x.bundle.degree.hn.gt t ∈ Set.range r.M.cut

theorem bud_capacity (x : r.Pan X) (w : ℝ) :
    r.bud x w = r.M.R.capacity w x.sb.obj :=
  (x.bundle.capacity_eq_profit w).symm

variable {r} {x : r.Pan X} {t : ℝ} {d : (duo T).pred X}

theorem Ready.win [A.Valid] [r.Fledged] (hx : r.Ready x) (t : ℝ) :
    ∃ d, r.Win x t d := by
  obtain ⟨d,eq⟩ := Fledged.ge hx (-t)
  refine ⟨d,?_⟩
  rw [Win, eq]
  exact x.bundle.degree.opt_hn_ge _

theorem Win.reward (h : r.Win x t d) (w : ℝ) :
    x.bundle.degree.reward w (r.M.cut d) = ↑(r.bud x t + (w-t)*rk d : ℝ) := by
  rw [Degree.reward_shift _ w t, Degree.reward_eq_net, h,
    r.rk_pred, EReal.coe_add]

theorem Win.le (h : r.Win x t d) (w : ℝ) :
    r.bud x t + (w-t)*rk d ≤ r.bud x w := by
  rw [← EReal.coe_le_coe_iff, ← h.reward]
  unfold bud
  rw [← Degree.capacity_top]
  exact Degree.reward_le_capacity _ _ le_top

variable [r.M.R.IsDense]

theorem reward_base (hx : x.Bound) (Y : (r.M.bundle X).Cut) (w : ℝ) :
    (r.M.bundle X).degree.reward w Y =
      x.bundle.degree.reward w Y + ↑(x.cost Y) := by
  unfold Degree.reward
  rw [x.bundle.degree_apply, hx.d_bundle, add_right_comm, EReal.sub_add_cancel]
  rfl

theorem Win.base_le (h : r.Win x t d) (hx : x.Bound) (w : ℝ) :
    (r.bud x t + (w-t)*rk d) + x.cost (r.M.cut d) ≤
      (r.M.bundle X).degree.capacity (r.M.cut d) w := by
  rw [← EReal.coe_le_coe_iff, EReal.coe_add, ← h.reward, ← reward_base hx]
  exact Degree.reward_le_capacity _ _ le_rfl

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
