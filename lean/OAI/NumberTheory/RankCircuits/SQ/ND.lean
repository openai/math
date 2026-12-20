/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.RawPts
public import OAI.NumberTheory.RankCircuits.Flags.Hinge
public import OAI.NumberTheory.RankCircuits.Weave.Tail
public import OAI.NumberTheory.RankCircuits.Flags.Via

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX.Obj

open Growth NSA Arena
open scoped Classical

set_option synthInstance.maxSize 4096

variable {G g : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj}

namespace Flag

variable (X Y Z W : V.Flag)
variable (a b : G.R)

theorem nnorm_nonneg : 0 ≤ X.nnorm :=
  Pt.norm_nonneg X.unitPt
theorem nd_nonneg : 0 ≤ X.nd Y :=
  Pt.d_nonneg X.unitPt Y.unitPt
theorem nd₁_nonneg : 0 ≤ X.nd₁ Y :=
  Pt.d₁_nonneg X.unitPt Y.unitPt
theorem nowe_nonneg : 0 ≤ X.nowe Y a :=
  Pt.owe_nonneg X.unitPt Y.unitPt a
theorem ntail_nonneg : 0 ≤ X.ntail Y a :=
  Pt.tail_nonneg X.unitPt Y.unitPt a
theorem nd_self : X.nd X = 0 :=
  Pt.d_self X.unitPt
theorem nd_comm : X.nd Y = Y.nd X :=
  Pt.d_comm X.unitPt Y.unitPt
theorem nd₁_self : X.nd₁ X = 0 :=
  Pt.d₁_self X.unitPt
theorem nd₁_comm : X.nd₁ Y = Y.nd₁ X :=
  Pt.d₁_comm X.unitPt Y.unitPt
theorem nd_sq_npair : X.nd Y ^ 2 = X.npair X + Y.npair Y - 2 * X.npair Y :=
  Pt.d_sq_pair X.unitPt Y.unitPt
theorem npair_self : X.npair X = X.nnorm ^ 2 :=
  Pt.pair_self X.unitPt
theorem npair_comm : X.npair Y = Y.npair X :=
  Pt.pair_comm X.unitPt Y.unitPt
theorem nd_le : X.nd Y ≤ X.nnorm + Y.nnorm :=
  Pt.d_le X.unitPt Y.unitPt
theorem nd_triangle : X.nd Z ≤ X.nd Y + Y.nd Z :=
  Pt.d_triangle X.unitPt Y.unitPt Z.unitPt
theorem nd₁_triangle : X.nd₁ Z ≤ X.nd₁ Y + Y.nd₁ Z :=
  Pt.d₁_triangle X.unitPt Y.unitPt Z.unitPt
theorem abs_nd_sub : |X.nd Z - Y.nd Z| ≤ X.nd Y :=
  Pt.abs_d_sub X.unitPt Y.unitPt Z.unitPt
theorem abs_nd_sub_pair : |X.nd Z - Y.nd W| ≤ X.nd Y + Z.nd W :=
  Pt.abs_d_sub_pair X.unitPt Y.unitPt Z.unitPt W.unitPt
theorem abs_nnorm_sub : |X.nnorm - Y.nnorm| ≤ X.nd Y :=
  Pt.abs_norm_sub X.unitPt Y.unitPt
theorem abs_ntr_sub_le_nd₁ : |X.ntr - Y.ntr| ≤ X.nd₁ Y :=
  Pt.abs_tr_sub_le_d₁ X.unitPt Y.unitPt
theorem abs_npair : |X.npair Y| ≤ X.nnorm * Y.nnorm :=
  Pt.abs_pair X.unitPt Y.unitPt
theorem abs_npair_sub : |X.npair Z - Y.npair Z| ≤ X.nd Y * Z.nnorm :=
  Pt.abs_pair_sub X.unitPt Y.unitPt Z.unitPt
theorem abs_npair_diff : |X.npair Z + Y.npair W - X.npair W - Y.npair Z| ≤ X.nd Y * Z.nd W :=
  Pt.abs_pair_diff X.unitPt Y.unitPt Z.unitPt W.unitPt
theorem abs_nowe_sub : |X.nowe Y a - Z.nowe W a| ≤ X.nd₁ Z + Y.nd₁ W :=
  Pt.abs_owe_sub X.unitPt Y.unitPt Z.unitPt W.unitPt a
theorem abs_ntail_sub : |X.ntail Y a - Z.ntail W a| ≤ X.nd Z + Y.nd W :=
  Pt.abs_tail_sub X.unitPt Y.unitPt Z.unitPt W.unitPt a
theorem nowe_lipschitz_one_side : X.nowe Y a ≤ Z.nowe W a + (X.nowe Z 0 + W.nowe Y 0) :=
  Pt.owe_lipschitz_one_side X.unitPt Y.unitPt Z.unitPt W.unitPt a
theorem ntail_lipschitz_one_side : X.ntail Y a ≤ Z.ntail W a + (X.ntail Z 0 + W.ntail Y 0) :=
  Pt.tail_lipschitz_one_side X.unitPt Y.unitPt Z.unitPt W.unitPt a
theorem nowe_triangle : X.nowe Z (a + b) ≤ X.nowe Y a + Y.nowe Z b :=
  Pt.owe_triangle X.unitPt Y.unitPt Z.unitPt a b
theorem ntail_triangle : X.ntail Z (a + b) ≤ X.ntail Y a + Y.ntail Z b :=
  Pt.tail_triangle X.unitPt Y.unitPt Z.unitPt a b
theorem nowe_le_nd₁ : X.nowe Y 0 ≤ X.nd₁ Y :=
  Pt.owe_le_d₁ X.unitPt Y.unitPt
theorem ntail_le_nd : X.ntail Y 0 ≤ X.nd Y :=
  Pt.tail_le_d X.unitPt Y.unitPt


theorem nd₁_le_nd : X.nd₁ Y ≤ X.nd Y := by
  apply (X.unitPt.d₁_le_d Y.unitPt).trans
  exact mul_le_of_le_one_right (X.nd_nonneg Y) (by cash only
    [V.mass_unitView_le, V.unitView.mass.sqrt_props])

theorem nd₁_eq_nowe : X.nd₁ Y = X.nowe Y 0 + Y.nowe X 0 := rfl

theorem nd_sq_eq_ntail : (X.nd Y)^2 = (X.ntail Y 0)^2 + (Y.ntail X 0)^2 := by
  simpa only [Pt.shift_zero, neg_zero] using (X.unitPt.tail_sum Y.unitPt 0).symm

theorem ntr_zero : (0 : V.Flag).ntr = 0 := by rw [ntr, unitPt_zero, Pt.tr_zero]

theorem abs_ntr_le : |X.ntr| ≤ X.nnorm := by
  simpa only [ntr_zero, sub_zero, nd_zero] using
    (X.abs_ntr_sub_le_nd₁ 0).trans (X.nd₁_le_nd 0)

variable {r s : ℝˢ}

theorem nowe_shift (m : G.Mod r) : (X.shift r m).nowe Y a = X.nowe Y (a + G.res r) := by
  rw [nowe, unitPt_shift, Pt.owe_shift]

theorem ntail_shift (m : G.Mod r) : (X.shift r m).ntail Y a = X.ntail Y (a + G.res r) := by
  rw [ntail, unitPt_shift, Pt.tail_shift]

variable {X Y}

theorem box.nd_sq (hx : X.box r) (hy : Y.box s) (m : G.Mod r) (n : G.Mod s) :
    X.nd Y ^ 2 ≤ (G.res r + G.res s) * X.nd₁ Y :=
  (hx.unitPt m).d_sq_le (hy.unitPt n)

theorem box.nnorm (hx : X.box r) (m : G.Mod r) (hr : 0 ≤ r) :
    X.nnorm ≤ G.res r := by
  have : 0 ≤ G.res r := by rtrop only [m, hr]
  cash only [(hx.unitPt m).norm_sq, V.mass_unitView_le, this]

theorem Fits.nnorm (hx : X.Fits g) : g.Mod X.nnorm.val := by
  by_cases h : g ≤ G
  · obtain ⟨r, hr, m, b⟩ := hx.bound
    have := b.nnorm (m.mono h) hr
    rtrop only [X.nnorm_nonneg, this, m, h]
  · exact X.nnorm.mod.mono (le_of_not_ge h)

namespace Fits

theorem ntr (hx : X.Fits g) : g.Mod X.ntr.val := by
  rtrop only [X.abs_ntr_le, hx.nnorm]

theorem nd (hx : X.Fits g) (hy : Y.Fits g) : g.Mod (X.nd Y).val := by
  rtrop only [X.nd_nonneg Y, X.nd_le Y, hx.nnorm, hy.nnorm]

theorem npair (hx : X.Fits g) (hy : Y.Fits g) : g.Mod (X.npair Y).val := by
  rtrop only [X.abs_npair Y, hx.nnorm, hy.nnorm]

theorem nd₁ (hx : X.Fits g) (hy : Y.Fits g) : g.Mod (X.nd₁ Y).val := by
  rtrop only [X.nd₁_nonneg Y, X.nd₁_le_nd Y, hx.nd hy]

variable {a}

theorem nowe (hx : X.Fits g) (hy : Y.Fits g) (ma : g.Mod a.val) : g.Mod (X.nowe Y a).val := by
  let Z := X.shift a.val a.mod
  have h : Z.Fits g := hx.shift ma
  have e := X.nowe_shift Y 0 a.mod
  rw [zero_add, Scale.res_val] at e
  rw [←e]
  change g.Mod (Z.nowe Y 0).val
  rtrop only [Z.nowe_nonneg Y 0, Z.nowe_le_nd₁ Y, h.nd₁ hy]

theorem ntail (hx : X.Fits g) (hy : Y.Fits g) (ma : g.Mod a.val) : g.Mod (X.ntail Y a).val := by
  let Z := X.shift a.val a.mod
  have h : Z.Fits g := hx.shift ma
  have e := X.ntail_shift Y 0 a.mod
  rw [zero_add, Scale.res_val] at e
  rw [←e]; change g.Mod (Z.ntail Y 0).val
  rtrop only [Z.ntail_nonneg Y 0, Z.ntail_le_nd Y, h.nd hy]

theorem tiny_nd_iff (hx : X.Fits g) (hy : Y.Fits g) :
    g.Tiny (X.nd Y).val ↔ g.Tiny (X.nd₁ Y).val := by
  refine ⟨fun h => by rtrop only [h, X.nd₁_le_nd Y, X.nd₁_nonneg Y], fun h => ?_⟩
  have xm : X.Fits (min g G) := by rcases min_choice g G with e|e <;> rw [e]; exact hx; exact fits_same X
  have ym : Y.Fits (min g G) := by rcases min_choice g G with e|e <;> rw [e]; exact hy; exact fits_same Y
  obtain ⟨r, -, m, bx, by'⟩ := xm.both ym
  have n := m.mono (min_le_right ..)
  rtrop only [h, m.mono (min_le_left ..), n, bx.nd_sq by' n n]

end Fits

section
variable {κD : HX.Sig G} {D : HX G κD} {U : D.Obj} {a} {X' Y' : U.Flag} {c d : G.R}

theorem ntail_sq_le_approx (hg : g ≤ G) (hx : X.Fits g) (hy : Y.Fits g) (ma : g.Mod a.val)
    (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : ∀ t : G.R, g.Mod t.val → t ≤ a →
      c * X.nowe Y t ≤ₐ[G.res g.v] d * X'.nowe Y' t) :
    c * (X.ntail Y a)^2 ≤ₐ[G.res g.v] d * (X'.ntail Y' a)^2 := by
  obtain ⟨r, -, m, bx, by'⟩ := hx.both hy
  let b := min a (-(2 * G.res r))
  have mb : g.Mod b.val := by rtrop +zetaDelta only [ma, m, hg]
  have e : X.ntail Y b = 0 :=
    (bx.unitPt (m.mono hg)).tail_zero (by'.unitPt (m.mono hg)) (by cash only [])
  obtain ⟨t, lo, hi, k⟩ := X.unitPt.exists_tail_sq_le_weights Y.unitPt X'.unitPt Y'.unitPt
    (min_le_left a _) e hc hd
  change c * (X.ntail Y a)^2 ≤ d * (X'.ntail Y' a)^2 +
    2 * (a-b) * (c * X.nowe Y t - d * X'.nowe Y' t) at k
  change b ≤ t at lo
  have ht := h t (by rtrop only [lo, hi, ma, mb]) hi
  rtrop only [k, ht, ma, mb, lo.trans hi, hg]

theorem unsquare_ale {x y s : G.R} (h : x^2 ≤ₐ[s] y^2) (hy : 0 ≤ y) : x ≤ₐ[s] y := by
  by_cases e : x ≤ y
  · trop only [e]
  have f : (x-y)^2 ≤ x^2-y^2 := by cash only [hy, e]
  trop only [f, h]

theorem ntail_le_approx (hg : g ≤ G) (hx : X.Fits g) (hy : Y.Fits g) (ma : g.Mod a.val)
    (h : ∀ t : G.R, g.Mod t.val → t ≤ a →
      X.nowe Y t ≤ₐ[G.res g.v] X'.nowe Y' t) :
    X.ntail Y a ≤ₐ[G.res g.v] X'.ntail Y' a := by
  have k := ntail_sq_le_approx (X' := X') (Y' := Y') hg hx hy ma zero_le_one zero_le_one
    (by simpa only [one_mul])
  simp only [one_mul] at k
  exact unsquare_ale k (X'.ntail_nonneg Y' a)

theorem nd_sq_le_approx (hg : g ≤ G) (hx : X.Fits g) (hy : Y.Fits g)
    (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : ∀ t : G.R, g.Mod t.val → t ≤ 0 →
      c * X.nowe Y t ≤ₐ[G.res g.v] d * X'.nowe Y' t)
    (k : ∀ t : G.R, g.Mod t.val → t ≤ 0 →
      c * Y.nowe X t ≤ₐ[G.res g.v] d * Y'.nowe X' t) :
    c * (X.nd Y)^2 ≤ₐ[G.res g.v] d * (X'.nd Y')^2 := by
  have mz : g.Mod (0:G.R).val := by rtrop only
  rw [nd_sq_eq_ntail, nd_sq_eq_ntail, mul_add, mul_add]
  trop only [ntail_sq_le_approx hg hx hy mz hc hd h, ntail_sq_le_approx hg hy hx mz hc hd k]

theorem nd_le_approx (hg : g ≤ G) (hx : X.Fits g) (hy : Y.Fits g)
    (h : ∀ t : G.R, g.Mod t.val → t ≤ 0 →
      X.nowe Y t ≤ₐ[G.res g.v] X'.nowe Y' t)
    (k : ∀ t : G.R, g.Mod t.val → t ≤ 0 →
      Y.nowe X t ≤ₐ[G.res g.v] Y'.nowe X' t) :
    X.nd Y ≤ₐ[G.res g.v] X'.nd Y' := by
  refine unsquare_ale ?_ (X'.nd_nonneg Y')
  simpa only [one_mul] using nd_sq_le_approx (X' := X') (Y' := Y') hg hx hy zero_le_one zero_le_one
    (by simpa only [one_mul]) (by simpa only [one_mul])

end

end Flag

namespace Iso

variable {W : C.Obj} (u : V ≃ₕ W) (X Y : V.Flag) (a : G.R)

include u

theorem volumeUnit_eq : V.volumeUnit = W.volumeUnit := by
  unfold volumeUnit
  rw [u.dim_eq]

theorem npair_move : (u.move X).npair (u.move Y) = X.npair Y := by
  rw [Flag.npair_eq, Flag.npair_eq, u.volumeUnit_eq, u.pair_move]

theorem nowe_move : (u.move X).nowe (u.move Y) a = X.nowe Y a := by
  rw [Flag.nowe_eq, Flag.nowe_eq, Flag.owe_eq_val, Flag.owe_eq_val, ← u.move_shift,
    u.over_move, u.volumeUnit_eq]

theorem nd_move : (u.move X).nd (u.move Y) = X.nd Y := by
  apply (sq_eq_sq₀ ((u.move X).nd_nonneg _) (X.nd_nonneg _)).mp
  simp only [Flag.nd_sq_npair, u.npair_move]

theorem nd₁_move : (u.move X).nd₁ (u.move Y) = X.nd₁ Y := by
  simp only [Flag.nd₁_eq_nowe, u.nowe_move]

theorem ntr_move : (u.move X).ntr = X.ntr := by
  rw [Flag.ntr_eq, Flag.ntr_eq, u.tr_move, u.volumeUnit_eq]

theorem nnorm_move : (u.move X).nnorm = X.nnorm := by
  simpa only [u.move_zero, Flag.nd_zero] using u.nd_move X 0

end Iso

end OAI.NumberTheory.RankCircuits.HX.Obj
