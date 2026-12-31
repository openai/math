module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Fiber
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.PeelAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RankAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.KernelLaws
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic
import OAI.NumberTheory.Langlands.Profile.ConvDense
import OAI.NumberTheory.Langlands.Profile.Jordan.JordanOps
import OAI.NumberTheory.Langlands.CutsGap
import OAI.NumberTheory.Langlands.TensorPP.PPBasic

/-!
# Peel calculus

From fiber estimates to limits (first thickness, then width).
Includes verification in the generic fiber.

## Fixed widths
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
open ArithmeticIntersections Filter
open scoped Topology Ac

variable {R : Arith} {K : Sky} {S : Seat R K}

/-- Shorthand for the scalar-kernel properties. -/
structure Fitted (S : Seat R K) : Prop extends S.Valid where
  kernel {w} : 0 ≤ w → Tape.IsKernel (S.l.kernel w) 1
  rank {w} (hw : 0 ≤ w) (F) : rk (S.l.kernel w F) = max (w - F.mass) 0

variable {d e : ℝ}

namespace Fitted

variable (h : S.Fitted)
include h

theorem rankT {w} (hw : 0 ≤ w) : (S.t.T w).rank = w := by
  have h0 := h.rank hw 0
  rw [(h.kernel hw).zero, Profile.mass_zero, sub_zero, max_eq_left hw, Sb.rk_top] at h0
  exact h0

theorem rank_fit {w} {F : Profile K.G} (hw : F.mass ≤ w) :
    rk (S.l.kernel w F) = w - F.mass := by
  rw [h.rank (F.mass_nonneg.trans hw), max_eq_left (sub_nonneg.mpr hw)]

theorem rankET (C : R.Bundle) {w} (hw : 0 ≤ w) :
    (S.ET C w).rank = w * C.rank :=
  (R.rank_tensor ..).trans (congrArg (· * C.rank) (h.rankT hw))

end Fitted

namespace Seam.Valid

open PeelFiber

variable {M : S.Seam d e} (hm : M.Valid) (hs : S.Fitted)
include hm hs

theorem rank_N : rk M.N = M.m := by
  have hx : M.B.mass ≤ e := hm.mass.le.trans (sub_le_self _ hm.pos.le)
  rw [N, hs.rank_fit hx, hm.mass, sub_sub_cancel]

theorem rank_multiplier {F : Profile K.G} (hF : F.mass ≤ d - e) :
    rk (M.multiplier F) = d - e - F.mass + M.m := by
  have hu : (M.B + F).mass ≤ d := by
    rw [Profile.mass_add, hm.mass]
    linarith only [hm.pos, hF]
  rw [multiplier, hs.rank_fit hu, Profile.mass_add, hm.mass]
  ring

theorem rank_full (F : Profile K.G) (hF : F.mass = d - e) :
    rk (M.multiplier F) = M.m := by
  rw [hm.rank_multiplier hs hF.le, hF, sub_self, zero_add]

theorem generic_cross : (generic R).Cross M where
  pos := hm.pos
  big_rank := hm.rank_N hs
  small_rank := hm.rank_full hs
  big := hm.big.generic
  small F hF := (hm.small F hF).generic

theorem window_cross {p} (hp : p ∈ S.m.retained)
    (z : (S.P.place p).Eval) (a b : ℝ) : (window S z a b).Cross M where
  pos := hm.pos
  big_rank := hm.rank_N hs
  small_rank := hm.rank_full hs
  big := hm.big.sp hp a b
  small F hF := (hm.small F hF).sp hp a b

end Seam.Valid

namespace PeelFiber

/-- The limiting defect is at most c (no convergence assumption). -/
def Cost (W : PeelFiber R) (P : S.Peeler) (d e : ℝ) (F : Profile K.G)
    (C : R.Bundle) (x : W.pred (S.ET C d)) (y : W.pred (S.ET C e)) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, W.defect (P.seam d e n) F C x y ≤ c + ε

def port (W : PeelFiber R) (S : Seat R K) (C : R.Bundle) (w : ℝ)
    (F : Profile K.G) : W.pred (S.ET C w) :=
  W.sp (S.ET C w) (S.slot C w F).ofDual

structure Test (W : PeelFiber R) (P : S.Peeler) (d e w : ℝ) : Prop where
  hs : S.Fitted
  works : P.Works d e
  he : 0 < e
  hd : e ≤ d
  v : W.Valid w
  cr (n) : W.Cross (P.seam d e n)

variable {W : PeelFiber R} {P : S.Peeler} {w : ℝ} {F : Profile K.G} {C : R.Bundle}
variable {x x' : W.pred (S.ET C d)} {y y' : W.pred (S.ET C e)} {c c' : ℝ}

theorem Cost.mono (h : W.Cost P d e F C x y c) (hl : c ≤ c') :
    W.Cost P d e F C x y c' :=
  fun _ hε => (h _ hε).mono fun _ hn => hn.trans (by gcongr)

theorem cost_zero (h : ∀ ε : ℝ, 0 < ε → W.Cost P d e F C x y ε) :
    W.Cost P d e F C x y 0 := by
  intro ε hε
  filter_upwards [h _ (half_pos hε) _ (half_pos hε)] with _ hn using hn.trans (by linarith)

namespace Test

variable (t : W.Test P d e w)
include t

theorem cost_iff :
    W.Cost P d e F C x y 0 ↔
    Tendsto (fun n => W.defect (P.seam d e n) F C x y) atTop (𝓝 0) := by
  constructor
  · intro h
    apply tendsto_order.2
    refine ⟨fun a ha => Eventually.of_forall fun n =>
      ha.trans_le (t.v.defect_nonneg (t.cr n) ..), fun b hb => ?_⟩
    filter_upwards [h _ (half_pos hb)] with n hn using hn.trans_lt (by linarith)
  · intro h ε hε
    exact h.eventually (ge_mem_nhds (by linarith))

set_option backward.isDefEq.respectTransparency.types false in
theorem sup (h : W.Cost P d e F C x y c) (h' : W.Cost P d e F C x' y' c') :
    W.Cost P d e F C (x ⊔ x') (y ⊔ y') (c + c') := by
  intro ε hε
  filter_upwards [h _ (half_pos hε), h' _ (half_pos hε)] with n hn hn'
  exact (t.v.defect_sup (t.cr n) ..).trans ((add_le_add hn hn').trans (by linarith))

set_option backward.isDefEq.respectTransparency.types false in
theorem inf (h : W.Cost P d e F C x y c) (h' : W.Cost P d e F C x' y' c') :
    W.Cost P d e F C (x ⊓ x') (y ⊓ y') (c + c') := by
  intro ε hε
  filter_upwards [h _ (half_pos hε), h' _ (half_pos hε)] with n hn hn'
  exact (t.v.defect_inf (t.cr n) ..).trans ((add_le_add hn hn').trans (by linarith))

set_option backward.isDefEq.respectTransparency.types false in
theorem mono (h : W.Cost P d e F C x y c) (hx : x ≤ x') (hy : y' ≤ y) :
    W.Cost P d e F C x' y' c := by
  intro ε hε
  filter_upwards [h ε hε] with n hn
  exact (t.v.defect_mono (t.cr n) F C hx hy).trans hn

theorem left (h : W.Cost P d e F C x y c) (x') :
    W.Cost P d e F C x' y (c + W.len.gap x x') := by
  intro ε hε
  filter_upwards [h ε hε] with n hn
  apply (t.v.defect_left (t.cr n) F C x' x y).trans
  linarith

theorem right (hf : F.mass = d - e) (h : W.Cost P d e F C x y c) (y') :
    W.Cost P d e F C x y' (c + W.len.gap y' y) := by
  intro ε hε
  filter_upwards [h ε hε] with n hn
  apply (t.v.defect_right (t.cr n) F C hf x y' y).trans
  linarith

theorem of_zero (h : W.Cost P d e 0 C x y c) (F : Profile K.G) :
    W.Cost P d e F C x y c := by
  intro ε hε
  filter_upwards [h ε hε] with n hn
  refine le_trans (t.v.defect_multiplier (t.cr n) F C ?_ x y) hn
  exact (t.hs.kernel (t.he.le.trans t.hd)).anti (add_le_add le_rfl bot_le)
theorem rect (hf : F.mass ≤ d - e) {H : Profile K.G} (hh : H.mass < e) (hj : H.Jordan)
    (C : R.Bundle) (c : W.pred C) :
    W.Cost P d e F C
      (W.tx.rect (W.sp (S.t.T d) (S.l.kernel d (F + H))) c)
      (W.tx.rect (W.sp (S.t.T e) (S.l.kernel e H)) c) 0 := by
  have h := (t.works.leak hf hh hj).const_mul (W.len c)
  rw [mul_zero] at h
  intro ε hε
  filter_upwards [h.eventually (ge_mem_nhds (show 0 < 0 + ε by linarith))] with n hn
  exact (t.v.defect_rect (t.cr n) F C _ _ _).trans hn

set_option backward.isDefEq.respectTransparency.types false in
theorem static (F : Profile K.G) (C : R.Bundle) (c : W.pred C) :
    W.Cost P d e F C (W.tx.lcyl _ c) (W.tx.lcyl _ c) 0 := by
  apply t.of_zero
  have hh := t.rect (F := 0) (by rw [Profile.mass_zero]; exact sub_nonneg.mpr t.hd)
    (H := 0) (by rw [Profile.mass_zero]; exact t.he) Profile.Jordan.zero C c
  rwa [add_zero, (t.hs.kernel (t.he.le.trans t.hd)).zero, (t.hs.kernel t.he.le).zero,
    t.v.top, t.v.top, W.tx.top_rect, W.tx.top_rect] at hh

end Test

namespace Valid

variable (v : W.Valid w)
include v

theorem port_eq (S : Seat R K) (C : R.Bundle) (u : ℝ) (F : Profile K.G) :
    W.port S C u F = W.tx.rect (W.sp (S.t.T u) (S.l.kernel u F)) ⊤ := by
  rw [← v.top C, ← v.sp_rect, Sb.tensor_top]
  rfl

variable (hs : S.Fitted) (C : R.Bundle) {u : ℝ}

set_option backward.isDefEq.respectTransparency.types false in
theorem len_port (u : ℝ) (F : Profile K.G) :
    W.len (W.port S C u F) = rk (S.l.kernel u F) * W.len (⊤ : W.pred C) := by
  rw [v.port_eq, v.len_rect]

include hs

set_option backward.isDefEq.respectTransparency.types false in
theorem anti_port (hu : 0 ≤ u) : Antitone (W.port S C u) := by
  intro F G h
  rw [v.port_eq, v.port_eq]
  exact W.tx.rect_mono (v.sp_mono _ ((hs.kernel hu).anti h)) le_rfl

set_option backward.isDefEq.respectTransparency.types false in
theorem gap_port (hu : 0 ≤ u) (F G : Profile K.G) :
    W.len.gap (W.port S C u F) (W.port S C u G) ≤
      dist F G * W.len (⊤ : W.pred C) := by
  refine le_trans (sub_le_sub le_rfl
    (v.mono (le_inf (v.anti_port hs C hu (le_sup_left (b := G)))
      (v.anti_port hs C hu le_sup_right)))) ?_
  rw [v.len_port, v.len_port, (hs.kernel hu).sup, ← sub_mul, dist_comm]
  apply mul_le_mul_of_nonneg_right _ (v.mono.nonneg _)
  apply ((hs.kernel hu).gap_le F G).trans
  rw [one_mul]
  exact G.mass_sub_le_dist _

end Valid

namespace Test

variable (t : W.Test P d e w)
include t

set_option backward.isDefEq.respectTransparency.types false in
theorem slot (hf : F.mass ≤ d - e) {H : Profile K.G} (hh : H.mass < e) (hj : H.Jordan)
    (C : R.Bundle) :
    W.Cost P d e F C (W.port S C d (F + H)) (W.port S C e H) 0 := by
  rw [t.v.port_eq, t.v.port_eq]
  exact t.rect hf hh hj C ⊤

set_option backward.isDefEq.respectTransparency.types false in
theorem slot_full (hf : F.mass = d - e) (H : Profile K.G) (C : R.Bundle) :
    W.Cost P d e F C (W.port S C d (F + H)) (W.port S C e H) 0 := by
  rcases le_or_gt e H.mass with hle | hh
  · have hz : W.len (W.port S C e H) = 0 := by
      rw [t.v.len_port, t.hs.rank t.he.le, max_eq_right (sub_nonpos.mpr hle), zero_mul]
    intro ε hε
    refine Eventually.of_forall fun n => le_trans ?_ (show 0 ≤ 0 + ε by linarith)
    rw [defect, RawPP.Length.gap, t.v.len_small, hz, mul_zero]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (t.v.mono.nonneg _)) (t.cr n).pos.le
  apply cost_zero
  intro ε hε
  have hpos := t.v.mono.nonneg (⊤ : W.pred C)
  obtain ⟨G,hj,hm,_,hd⟩ := H.exists_jordan_approx
    (div_pos (half_pos hε) (add_pos_of_nonneg_of_pos hpos zero_lt_one))
  have hd' := (lt_div_iff₀ (add_pos_of_nonneg_of_pos hpos zero_lt_one)).mp hd
  refine (t.left (t.right hf (t.slot hf.le (hm.trans_lt hh) hj C) _) _).mono ?_
  rw [zero_add]
  apply (add_le_add (t.v.gap_port t.hs C t.he.le H G)
    (t.v.gap_port t.hs C (t.he.le.trans t.hd) _ _)).trans
  rw [add_comm F G, add_comm F H, Profile.dist_add, dist_comm H G]
  linarith only [hd', dist_nonneg (x := G) (y := H)]

theorem len (hf : F.mass = d - e) (h : W.Cost P d e F C x y c) :
    W.len y ≤ W.len x + c := by
  apply le_of_forall_pos_le_add
  intro ε hε
  rw [add_assoc]
  obtain ⟨n,hn⟩ := (h ε hε).exists
  exact (t.v.len_le (t.cr n) F C hf x y).trans (by gcongr)

set_option backward.isDefEq.respectTransparency.types false in
theorem gap (hf : F.mass = d - e) (h : W.Cost P d e F C x y c) :
    W.len.gap (W.port S C d F) x ≤
      W.len (⊤ : W.pred (S.ET C e)) - W.len y + c := by
  have hz := t.slot_full hf 0 C
  have hz' : W.port S C e 0 = ⊤ := by
    rw [t.v.port_eq, (t.hs.kernel t.he.le).zero, t.v.top, W.tx.top_rect, W.tx.lcyl_top]
  rw [add_zero, hz'] at hz
  have hl := t.len hf (t.inf hz h)
  rw [top_inf_eq, zero_add] at hl
  rw [RawPP.Length.gap, t.v.len_port, t.hs.rank_fit (by rw [hf]; linarith only [t.he]),
    hf, sub_sub_cancel, t.v.len_top, t.v.len_top, t.hs.rankET C t.he.le]
  linarith

end Test

private theorem scale {f g : ℕ → ℝ} {k : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, f n ≤ c + ε)
    (hk : 0 ≤ k) (hle : ∀ n, g n ≤ k * f n) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, g n ≤ k * c + ε := by
  intro ε hε
  rcases hk.eq_or_lt with hk | hk
  · subst k
    simp only [zero_mul, zero_add] at hle ⊢
    exact Eventually.of_forall fun n => (hle n).trans hε.le
  filter_upwards [h _ (div_pos hε hk)] with n hn
  apply (hle n).trans
  simpa only [mul_add, mul_div_cancel₀ ε hk.ne'] using mul_le_mul_of_nonneg_left hn hk.le

theorem Test.expand (t : W.Test P d e w) (h : W.Cost P d e F C x y c) (D : R.Bundle) :
    W.Cost P d e F (C.tensor D) (W.tx.cyl12 D x) (W.tx.cyl12 D y) (D.rank * c) :=
  scale h (R.rank_nonneg _) fun _ => (t.v.defect_expand ..).le

theorem Test.sp (t : W.Test P d e w) {x y}
    (h : (generic R).Cost P d e F C x y c) :
    W.Cost P d e F C (W.sp (S.ET C d) x) (W.sp (S.ET C e) y) (w * c) :=
  scale h t.v.nonneg fun n => t.v.defect_sp (t.cr n) F C x y

theorem generic_test (hs : S.Fitted) (hp : P.Valid) (he : 0 < e) (hd : e ≤ d) :
    (generic R).Test P d e 1 where
  hs := hs
  works := hp he hd
  he := he
  hd := hd
  v := generic_valid R
  cr n := ((hp he hd).seam n).generic_cross hs

theorem Test.reframe (t : (generic R).Test P d e 1) {x y}
    (h : (generic R).Cost P d e F C x y c)
    (D : R.Bundle) (f : Mor C.gen D.gen) :
    (generic R).Cost P d e F D
      (((S.t.T d).gen ◁ₐ f).push x) (((S.t.T e).gen ◁ₐ f).push y) c := by
  intro ε hε
  filter_upwards [h ε hε] with n hn
  exact ((P.seam d e n).defect_map F C D f (t.cr n).pos
    (OrderDual.toDual x) (OrderDual.toDual y)).trans hn

end PeelFiber
end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat

/-!
## Large-width peel calculus on any fiber
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
open ArithmeticIntersections Filter
open scoped Topology Ac

variable {R : Arith} {K : Sky} {S : Seat R K}

namespace PeelFiber

abbrev Family (W : PeelFiber R) (S : Seat R K) (C : R.Bundle) :=
  ∀ u : ℝ, W.pred (S.ET C u)

/-- The relation on a chosen fiber. -/
def Rel (W : PeelFiber R) (P : S.Peeler) (F : Profile K.G)
    (C : R.Bundle) (x y : W.Family S C) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ e in atTop, ∀ᶠ n in atTop,
    W.defect (P.seam (e + F.mass) e n) F C (x _) (y _) ≤ ε

def Series (W : PeelFiber R) (P : S.Peeler) (w : ℝ) : Prop :=
  ∀ ⦃d e⦄, 0 < e → e ≤ d → W.Test P d e w

variable {W : PeelFiber R} {P : S.Peeler} {w : ℝ} {F : Profile K.G} {C : R.Bundle}
variable {x x' y y' : W.Family S C}

theorem Rel.cost (h : W.Rel P F C x y) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ e in atTop, W.Cost P (e + F.mass) e F C (x _) (y _) ε := by
  filter_upwards [h ε hε] with e he δ hδ
  filter_upwards [he] with n hn using hn.trans (le_add_of_nonneg_right hδ.le)

theorem rel_of_cost
    (h : ∀ ε > (0 : ℝ), ∀ᶠ e in atTop, W.Cost P (e + F.mass) e F C (x _) (y _) ε) :
    W.Rel P F C x y := by
  intro ε hε
  filter_upwards [h _ (half_pos hε)] with e he
  simpa only [add_halves] using he _ (half_pos hε)

private theorem small_cost (k : ℝ)
    (h : ∀ ε > (0 : ℝ), ∀ᶠ e in atTop, W.Cost P (e + F.mass) e F C (x _) (y _) (k * ε)) :
    W.Rel P F C x y := by
  apply rel_of_cost
  intro δ hδ
  have hε := div_pos hδ (show 0 < max k 1 by positivity)
  filter_upwards [h _ hε] with e he
  apply he.mono
  exact (mul_le_mul_of_nonneg_right (le_max_left _ _) hε.le).trans
    (mul_div_cancel₀ _ (by positivity)).le

namespace Series

variable (s : W.Series P w)
include s

theorem tests (F : Profile K.G) :
    ∀ᶠ e in atTop, W.Test P (e + F.mass) e w := by
  filter_upwards [eventually_gt_atTop (0:ℝ)] with e he
  exact s he (le_add_of_nonneg_right F.mass_nonneg)

set_option backward.isDefEq.respectTransparency.types false in
theorem sup (h : W.Rel P F C x y) (h' : W.Rel P F C x' y') :
    W.Rel P F C (x ⊔ x') (y ⊔ y') := by
  apply small_cost 2
  intro ε hε
  filter_upwards [s.tests F, h.cost hε, h'.cost hε] with e t a b
  rw [two_mul]
  exact t.sup a b

set_option backward.isDefEq.respectTransparency.types false in
theorem inf (h : W.Rel P F C x y) (h' : W.Rel P F C x' y') :
    W.Rel P F C (x ⊓ x') (y ⊓ y') := by
  apply small_cost 2
  intro ε hε
  filter_upwards [s.tests F, h.cost hε, h'.cost hε] with e t a b
  rw [two_mul]
  exact t.inf a b

theorem approx
    (h : ∀ ε > (0:ℝ), ∃ x' y', W.Rel P F C x' y' ∧
      ∀ᶠ u in atTop, W.len.gap (x' u) (x u) ≤ ε ∧ W.len.gap (y u) (y' u) ≤ ε) :
    W.Rel P F C x y := by
  apply small_cost 3
  intro ε hε
  obtain ⟨x',y',hr,ha⟩ := h ε hε
  have ht : Tendsto (fun u => u + F.mass) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right F.mass_nonneg) tendsto_id
  filter_upwards [s.tests F, hr.cost hε, ht.eventually ha, ha] with e t a b c
  refine (t.right (by abel) (t.left a _) _).mono ?_
  exact (add_le_add (add_le_add le_rfl b.1) c.2).trans (by linarith)

theorem mono (h : W.Rel P F C x y) (hx : ∀ᶠ u in atTop, W.len.gap (x u) (x' u) ≤ 0)
    (hy : ∀ᶠ u in atTop, W.len.gap (y' u) (y u) ≤ 0) :
    W.Rel P F C x' y' := by
  apply s.approx
  intro ε hε
  refine ⟨x,y,h,?_⟩
  filter_upwards [hx,hy] with u a b using ⟨a.trans hε.le, b.trans hε.le⟩

set_option backward.isDefEq.respectTransparency.types false in
theorem rank (h : W.Rel P F C x y) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ e in atTop, W.len.gap (W.port S C (e + F.mass) F) (x _) ≤
      W.len (⊤ : W.pred (S.ET C e)) - W.len (y e) + ε := by
  filter_upwards [s.tests F, h.cost hε] with e t a using t.gap (by abel) a

theorem slot (F H : Profile K.G) (C : R.Bundle) :
    W.Rel P F C (fun u => W.port S C u (F + H)) (fun u => W.port S C u H) := by
  apply rel_of_cost
  intro ε hε
  filter_upwards [s.tests F] with e t
  exact (t.slot_full (by abel) H C).mono hε.le

theorem static (F : Profile K.G) (C : R.Bundle) (c : W.pred C) :
    W.Rel P F C (fun _ => W.tx.lcyl _ c) (fun _ => W.tx.lcyl _ c) := by
  apply rel_of_cost
  intro ε hε
  filter_upwards [s.tests F] with e t using (t.static F C c).mono hε.le

theorem expand (h : W.Rel P F C x y) (D : R.Bundle) :
    W.Rel P F (C.tensor D)
      (fun u => W.tx.cyl12 D (x u)) (fun u => W.tx.cyl12 D (y u)) := by
  apply small_cost D.rank
  intro ε hε
  filter_upwards [s.tests F, h.cost hε] with e t a using t.expand a D

theorem sp {x y} (h : (generic R).Rel P F C x y) :
    W.Rel P F C
      (fun u => W.sp (S.ET C u) (x u)) (fun u => W.sp (S.ET C u) (y u)) := by
  apply small_cost w
  intro ε hε
  filter_upwards [s.tests F, h.cost hε] with e t a using t.sp a

end Series

theorem generic_series (hs : S.Fitted) (hp : P.Valid) :
    (generic R).Series P 1 :=
  fun _ _ he hd => generic_test hs hp he hd

theorem Series.reframe (s : (generic R).Series P 1) {x y}
    (h : (generic R).Rel P F C x y)
    (D : R.Bundle) (f : Mor C.gen D.gen) :
    (generic R).Rel P F D (fun u => ((S.t.T u).gen ◁ₐ f).push (x u))
      (fun u => ((S.t.T u).gen ◁ₐ f).push (y u)) := by
  apply rel_of_cost
  intro ε hε
  filter_upwards [s.tests F, h.cost hε] with e t a using t.reframe a D f

end PeelFiber
end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat

/-!
## Generic peel calculus
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
open ArithmeticIntersections Filter
open scoped Topology Ac

variable {R : Arith} {K : Sky} {S : Seat R K}

namespace PeelFiber

open OrderDual

variable {P : S.Peeler} {F : Profile K.G} {C : R.Bundle}
variable {d e : ℝ}

private theorem gen_gap (A : R.Bundle) (x y : A.Cutᵒᵈ) :
    gap x y = (generic R).len.gap (X := A) y.ofDual x.ofDual :=
  gap_toDual x.ofDual y.ofDual

set_option backward.isDefEq.respectTransparency.types false in
private theorem gen_rk (A : R.Bundle) (x : A.Cutᵒᵈ) :
    rk x = (generic R).len (⊤ : (generic R).pred A) -
      (generic R).len (X := A) x.ofDual := by
  change rk (toDual x.ofDual) = _
  rw [rk_toDual, Ranked.dualOffset_eq, Sb.rk_bot, zero_add]
  rfl

private theorem gen_st (S : Seat R K) (C : R.Bundle) (u : ℝ) (z : C.Cut) :
    (S.st C u (toDual z)).ofDual = (generic R).tx.lcyl (Y := C) (S.t.T u) z :=
  (R.genTensor_lcyl _ _).symm

namespace Test

variable (t : (generic R).Test P d e 1)
include t

theorem carries (x : S.Ecut C d) (y : S.Ecut C e) :
    P.Carries d e F x y ↔ (generic R).Cost P d e F C x.ofDual y.ofDual 0 :=
  t.cost_iff.symm

theorem rules : P.Rules d e where
  sup h h' := by
    rw [t.carries] at h h' ⊢
    exact (t.inf h h').mono (add_zero _).le
  inf h h' := by
    rw [t.carries] at h h' ⊢
    exact (t.sup h h').mono (add_zero _).le
  mono h hx hy := by
    rw [t.carries] at h ⊢
    exact t.mono h hx hy
  approx := by
    intro F C x y h
    rw [t.carries]
    apply cost_zero
    intro ε hε
    obtain ⟨u,hu,hg⟩ := h ε hε
    rw [t.carries] at hu
    refine (t.left hu _).mono ?_
    rw [zero_add]
    exact (gen_gap (S.ET C d) x u).symm.le.trans hg
  of_zero h F := by
    rw [t.carries] at h ⊢
    exact t.of_zero h F
  slot F H C hf hh hj := (t.carries ..).mpr (t.slot hf hh hj C)
  static F C z := by
    dsimp only
    rw [t.carries, gen_st, gen_st]
    exact t.static F C z
  cyl := by
    intro F C x y h N
    dsimp only
    rw [t.carries] at h ⊢
    have h' := t.expand h N
    rw [generic_cyl12, generic_cyl12, mul_zero] at h'
    exact h'
  reframe h N j := by
    dsimp only
    rw [t.carries] at h ⊢
    exact t.reframe h N j.hom

end Test

theorem gen_rel {x y : ∀ u, S.Ecut C u} :
    P.Rel F x y ↔ (generic R).Rel P F C (fun u => (x u).ofDual) (fun u => (y u).ofDual) :=
  Iff.rfl

namespace Series

variable (s : (generic R).Series P 1)
include s

theorem calculus : P.Calculus where
  rank := by
    intro F C x y h ε hε
    filter_upwards [s.rank (gen_rel.mp h) hε] with e he
    rw [gen_gap (S.ET C _), gen_rk (S.ET C _)]
    exact he
  sup h h' := gen_rel.mpr (s.inf (gen_rel.mp h) (gen_rel.mp h'))
  inf h h' := gen_rel.mpr (s.sup (gen_rel.mp h) (gen_rel.mp h'))
  mono := by
    intro F C x y x' y' h hx hy
    rw [gen_rel] at h ⊢
    apply s.mono h
    · filter_upwards [hx] with u a
      exact (gen_gap (S.ET C _) (x' u) (x u)).symm.le.trans (gap_nonpos.mpr a)
    · filter_upwards [hy] with u b
      exact (gen_gap (S.ET C _) (y u) (y' u)).symm.le.trans (gap_nonpos.mpr b)
  approx := by
    intro F C x y h
    rw [gen_rel]
    apply s.approx
    intro ε hε
    obtain ⟨u,v,hr,ha⟩ := h ε hε
    refine ⟨_,_,gen_rel.mp hr,?_⟩
    filter_upwards [ha] with w hw
    exact ⟨(gen_gap (S.ET C w) (x w) (u w)).symm.le.trans hw.1,
      (gen_gap (S.ET C w) (v w) (y w)).symm.le.trans hw.2⟩
  slot F H C := gen_rel.mpr (s.slot F H C)
  static F C z := by
    dsimp only
    simp only [gen_rel, gen_st]
    exact s.static F C z
  cyl := by
    intro F C x y h N
    have h' := s.expand (gen_rel.mp h) N
    simp only [generic_cyl12] at h'
    exact gen_rel.mpr h'
  reframe h N j := gen_rel.mpr (s.reframe (gen_rel.mp h) N j.hom)

end Series
end PeelFiber
end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat

/-!
## Fitted scalar kernel laws
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
open ArithmeticIntersections Filter
open scoped Topology Ac

variable {R : Arith} {K : Sky} {S : Seat R K}

theorem Valid.fitted [Arith.Ambient R] [HaveTapeRank] (hs : S.Valid) :
    S.Fitted where
  toValid := hs
  kernel hw := by
    rw [← hs.mult]
    exact hs.phase.label.kernel_laws hs.phase.tape hw
  rank hw F := by
    rw [hs.phase.interpolates hw, hs.mult, one_mul]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
