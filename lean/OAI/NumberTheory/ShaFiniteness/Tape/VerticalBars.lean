module

public import OAI.NumberTheory.ShaFiniteness.Tape.VerticalStep
public import OAI.NumberTheory.ShaFiniteness.Tape.Basic
public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Build

/-!
# Vertical tower: bars by place

A bar from depth `a` to `b` is the place factor of the width `b-a` digit.
Transition along a shift with subsequent trimming to depths `c,d` is
given on digits by `vstep`, with shift amount adjusted by `a-c`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Square
open Stage.Obj
variable {D : Script} (S : Square D) (v : AllVPlace D.K)
variable {a b c d s t : ℝ}

def vshift (s a b c d : ℝ) :=
  S.pieceHom v.2 (S.vstep v.1 (b-a) (d-c) (a+s-c))

lemma val_vshift (ha : c ≤ a+s) (hb : d ≤ b+s) (x) :
    (S.vshift v s a b c d x).val = S.vstep v.1 (b-a) (d-c) (a+s-c) x.val :=
  S.val_pieceHom _ (S.vstep_spot v.1 v.2 (by linarith) (by linarith)) x

lemma vshift_low (a b d) :
    S.vshift v 0 a b a d = S.pieceHom v.2 (S.low v.1 (d-a) (b-a)) := by
  rw [vshift, add_zero, sub_self, S.vstep_zero]

lemma val_vshift_low (a) (h : d ≤ b) (x) :
    (S.vshift v 0 a b a d x).val = S.low v.1 (d-a) (b-a) x.val := by
  rw [S.val_vshift v (by linarith) (by linarith), add_zero, sub_self, S.vstep_zero]

@[implicit_reducible]
def vbars : Tower.Bars (S.vertMotion v) where
  bar a b := S.piece v.2 (b-a)
  trim _ _ := S.vshift v 0 _ _ _ _
  trim_self x := by
    apply Subtype.ext
    rw [S.val_vshift_low v _ le_rfl, S.low_self]; rfl
  inj {a b c} h := by
    intro x y e
    apply Subtype.ext
    have p := congrArg Subtype.val e
    have hc : c ≤ a+0 := by simpa
    have hb : b ≤ b+0 := by simp
    have hs := sub_nonneg.mpr hc
    rw [S.val_vshift v hc hb, S.val_vshift v hc hb,
      S.vstep_full v.1 hs (by ring)] at p
    exact S.send_pow_inj v.1 hs (by linarith) p
  surj {a b d} h := by
    rw [S.vshift_low]
    intro y
    have hd : d-a ≤ b-a := by linarith
    obtain ⟨y, rfl⟩ := S.surj_ontoPiece _ _ y
    obtain ⟨x, rfl⟩ := S.low_surjective v.1 hd y
    exact ⟨_, S.pieceHom_onto _ (S.low_spot v.2 hd) x⟩
  exact {a b c} h k := by
    rw [S.vshift_low, vshift, add_zero]
    have hs : 0 ≤ b-a := by linarith
    exact S.pieceHom_exact v.2 (S.vstep_spot _ _ hs (by linarith))
      (S.low_spot _ (by linarith)) (S.vstep_exact _ hs (by ring))
  shift s _ _ _ _ _ _ := S.vshift v s _ _ _ _
  semi_shift _ _ _ _ _ _ _ := (S.vshift ..).isHom
  shift_zero _ _ _ := rfl
  shift_shift s t {a b c d e f} ha hb hc hd x := by
    apply Subtype.ext
    rw [S.val_vshift v hc hd, S.val_vshift v ha hb,
      S.val_vshift v (by linarith) (by linarith), ← Hom.comp_apply,
      S.vstep_comp v.1 (sub_nonneg.mpr ha) (sub_nonneg.mpr hc) (by linarith),
      show a+s-c+(c+t-e) = a+(s+t)-e by ring]

/-- Vertical tower. -/
abbrev vtower := (S.vbars v).tower

def vread (d w) : (S.V w).obj ⟶ₒ (S.vtower v).bar 0 d :=
  (S.ontoPiece v.2 (d-0)).comp (S.low v.1 (d-0) w)

lemma vread_low (d w x) : S.vread v d d (S.low v.1 d w x) = S.vread v d w x := by
  unfold vread
  rw [Hom.comp_apply, Hom.comp_apply, ← Hom.comp_apply (S.low ..),
    S.low_low v.1 (show d-0 ≤ d by simp)]

lemma surj_vread (d) : Function.Surjective (S.vread v d d) :=
  (S.surj_ontoPiece v.2 (d-0)).comp (S.low_surjective v.1 (by simp))

lemma ker_vread (d) : (S.vread v d d).ker = (S.spot v.2 d).ker := by
  have k (e) (he : e = d) :
      ((S.ontoPiece v.2 e).comp (S.low v.1 e d)).ker = (S.spot v.2 d).ker := by
    subst e
    rw [S.low_self]
    ext x
    rw [Hom.mem_ker, Hom.mem_ker, ← Subtype.val_injective.eq_iff]
    rfl
  exact k (d-0) (sub_zero d)

lemma trim_vread (h : d ≤ b) (w x) :
    (S.vtower v).trim le_rfl h (S.vread v b w x) = S.vread v d w x := by
  rw [Tower.Bars.tower_trim]
  change S.vshift v 0 0 b 0 d ((S.ontoPiece _ _) _) = (S.ontoPiece _ _) _
  have hd : d-0 ≤ b-0 := by linarith
  rw [S.vshift_low, S.pieceHom_onto _ (S.low_spot v.2 hd)]
  exact congrArg _ (DFunLike.congr_fun (S.low_low v.1 hd w) x)

variable {f : D.R}

/-- Vertical operator on a bar. -/
def vbarOp (f : D.R) (a b) : (S.vtower v).bar a b ⟶ₒ (S.vtower v).bar a b :=
  S.pieceHom v.2 (S.lowAct v.1 (b-a) f)

lemma val_vbarOp (hf : f.Good D.n) (a b) (x : S.piece v.2 (b-a)) :
    Subtype.val (S.vbarOp v f a b x) = S.lowAct v.1 (b-a) f x.val :=
  S.val_pieceHom v.2 (S.spot_commute v.2 _ hf).symm.eq x

lemma vbarOp_read (hf : f.Good D.n) (d) {w w'} (h : w + f.cost D.n ≤ w') (x) :
    S.vbarOp v f 0 d (S.vread v d w x) = S.vread v d w' (S.send f w w' x) := by
  have p := S.pieceHom_onto v.2 (S.spot_commute v.2 (d-0) hf).symm.eq
    (S.low v.1 (d-0) w x)
  rw [← Hom.comp_apply (S.lowAct ..), ← S.low_send v.1 (d-0) hf h] at p
  exact p

lemma vbarOp_shift (hf : f.Good D.n) (s) (ha : c ≤ a+s) (hb : d ≤ b+s) (x) :
    S.vbarOp v f c d ((S.vtower v).bars.shift s ha hb x) =
    (S.vtower v).bars.shift s ha hb (S.vbarOp v f a b x) := by
  rw [Tower.Bars.tower_shift]
  apply Subtype.ext
  change Subtype.val (S.vbarOp v f c d (S.vshift v s a b c d x)) =
    (S.vshift v s a b c d (S.vbarOp v f a b x)).val
  erw [S.val_vbarOp v hf, S.val_vshift v ha hb, S.val_vshift v ha hb, S.val_vbarOp v hf,
    ← Hom.comp_apply, ← S.vstep_lowAct v.1 (sub_nonneg.mpr ha) (by linarith) hf]
  rfl

lemma shift_vread (hs : 0 ≤ s) (d) {w w'} (h : w + s ≤ w') (x) :
    (S.vtower v).bars.shift s (by linarith) (by linarith) (S.vread v d w x) =
    S.vread v d w' (S.send (D.pow v.1 s) w w' x) := by
  rw [Tower.Bars.tower_shift,
    ← S.vbarOp_read v (D.good_pow v.1 hs) d (D.wc_pow v.1 hs h)]
  change S.vshift v s 0 d 0 d _ = _
  rw [vshift, vstep, zero_add, sub_zero s, S.low_self]
  rfl

end OAI.NumberTheory.ShaFiniteness.Square
