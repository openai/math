module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Rel
import OAI.NumberTheory.Langlands.TensorPP.TripleLaws
import OAI.NumberTheory.Langlands.CutsGap
import OAI.NumberTheory.Langlands.PP.CutsBasic
import OAI.NumberTheory.Langlands.Sb.SbTensorLength

/-!
# Algebra of peel fibers

Metric and lattice lemmas for generic and evaluated fibers.
Includes tensor identities on the catalytic triple product,
with a possible fourth passive factor.
-/

@[expose] public section

noncomputable section

/-!
## An evaluated peel fiber

The common hypotheses for generic and local peel calculus:

* Length is monotone.
* Specialization is monotone and multiplies rank by the window width.
* It respects isomorphisms and tensor rectangles.
* Length multiplies exactly for rectangles with one side a specialization.

There is no need for positivity on the window cut lattice.
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
open ArithmeticIntersections Filter
open scoped Topology Ac

variable {R : Arith} {K : Sky} {S : Seat R K}

namespace PeelFiber

variable {W : PeelFiber R} {w : ℝ}

set_option backward.isDefEq.respectTransparency.types false in
/-- The common hypotheses. -/
structure Valid (W : PeelFiber R) (w : ℝ) : Prop where
  nonneg : 0 ≤ w
  mono : W.len.Mono
  top (A) : W.sp A ⊤ = ⊤
  sp_mono (A) : Monotone (W.sp A)
  len_sp (A) (p : A.Cut) : W.len (W.sp A p) = w * rk p
  sp_map {A B} (e : IsoA A B) (p : R.gen.pp.pred A) :
    W.sp B (R.gen.pp.map e.hom p) = W.map e.hom (W.sp A p)
  sp_rect (A B : R.Bundle) (p : A.Cut) (q : B.Cut) :
    W.sp (A.tensor B) (p.tensor q) = W.tx.rect (W.sp A p) (W.sp B q)
  len_rect (A B : R.Bundle) (p : A.Cut) (q : W.pred B) :
    W.len (W.tx.rect (W.sp A p) q) = rk p * W.len q

namespace Valid

variable (v : W.Valid w)
include v

theorem len_rect' (A B : R.Bundle) (p : W.pred A) (q : B.Cut) :
    W.len (W.tx.rect p (W.sp B q)) = rk q * W.len p := by
  erw [← W.len.map_iso_hom (tBraid (C := R.B) A B), W.tx.braid_rect, v.len_rect]

set_option backward.isDefEq.respectTransparency.types false in
theorem len_top (A : R.Bundle) : W.len (⊤ : W.pred A) = w * A.rank := by
  rw [← v.top, v.len_sp, Sb.rk_top]
  rfl

theorem len_cyl (A B : R.Bundle) (p : W.pred A) :
    W.len (W.tx.cyl B p) = B.rank * W.len p := by
  have h := v.len_rect' A B p ⊤
  erw [v.top, W.tx.rect_top, Sb.rk_top] at h
  exact h

theorem sp_tx (A B : R.Bundle) (p : A.Cut) (q : B.Cut) :
    W.sp (A.tensor B) (R.genTensor.rect p q) = W.tx.rect (W.sp A p) (W.sp B q) := by
  erw [R.genTensor_rect]
  exact v.sp_rect ..

theorem sp_cyl (A B : R.Bundle) (p : A.Cut) :
    W.sp (A.tensor B) (R.genTensor.cyl B p) = W.tx.cyl B (W.sp A p) := by
  erw [← R.genTensor.rect_top, v.sp_tx, v.top, W.tx.rect_top]

end Valid
set_option backward.isDefEq.respectTransparency.types false in
/-- Two-step specialization bound. The map is monotone and scales rank,
and a sum `d ⊕ b` is transverse on the target. -/
theorem gap_lift {W : PeelFiber R} {A B : R.Bundle}
    (hv : W.len.Mono) (i : A.Cut → W.pred B) (hi : Monotone i)
    (c : ℝ) (hc : 0 ≤ c) (hlen : ∀ x, W.len (i x) = c * rk x)
    (d b a : A.Cut) (h : i d ⊓ i b = ⊥) :
    W.len.gap (i a) (i d ⊔ i b) ≤ c * gap a (d ⊔ b) := by
  have hd : W.len (i d ⊔ i b) = c * (rk d + rk b) := by
    have he := W.len.sup_add_inf (i d) (i b)
    rw [h, W.len.bot, add_zero, hlen, hlen, ← mul_add] at he
    exact he
  rw [W.len.gap_eq, hd, gap_eq, mul_sub]
  apply sub_le_sub
  · rw [← hlen]
    exact hv (sup_le (hi le_sup_left)
      (sup_le (hi (le_sup_left.trans le_sup_right)) (hi (le_sup_right.trans le_sup_right))))
  · have h0 : 0 ≤ rk (d ⊓ b) := (Sb.rk_bot _).symm.le.trans (rk_mono bot_le)
    exact mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right h0).trans (rk_sup_add_rk_inf d b).le) hc

end PeelFiber
end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat

/-!
## Shuttling a catalytic factor
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat

open scoped Ac

variable {C : Ac} [Tensor C] {P : PP C} (T : TensorPP P.toRawPP)
variable {X Y Z : C}

/-- Swap a catalyst (Y) into the middle position. -/
def shuttle (X Y Z : C) : IsoA ((X ⊗ₒ Z) ⊗ₒ Y) (X ⊗ₒ Y ⊗ₒ Z) :=
  (tAssoc X Z Y).trans ((IsoA.refl X).tensor (tBraid Z Y))

theorem shuttle_hom (X Y Z : C) :
    (shuttle X Y Z).hom = (tAssoc X Z Y).hom ≫ₐ X ◁ₐ (tBraid Z Y).hom := rfl

theorem shuttle_cyl (p : P.pred (X ⊗ₒ Z)) (Y : C) :
    P.map (shuttle X Y Z).hom (T.cyl Y p) = T.cyl13 Y p :=
  P.map_seq ..

theorem shuttle_lcyl (X Z : C) (b : P.pred Y) :
    P.map (shuttle X Y Z).hom (T.lcyl (X ⊗ₒ Z) b) = T.lcyl X (T.cyl Z b) := by
  rw [shuttle_hom, P.map_seq, T.assoc_lcyl, ← T.lcyl_map, T.braid_lcyl]

theorem shuttle_rect (p : P.pred (X ⊗ₒ Z)) (b : P.pred Y) :
    P.map (shuttle X Y Z).hom (T.rect p b) =
      T.cyl13 Y p ⊓ T.lcyl X (T.cyl Z b) := by
  rw [TensorPP.rect, P.map_hom_inf, shuttle_cyl, shuttle_lcyl]

theorem shuttle_rect_rect (a : P.pred X) (b : P.pred Y) (c : P.pred Z) :
    P.map (shuttle X Y Z).hom (T.rect (T.rect a c) b) = T.rect a (T.rect b c) := by
  rw [shuttle_hom, P.map_seq, T.assoc_rect]
  have h := T.iso_rect (IsoA.refl X) (tBraid Z Y) a (T.rect c b)
  rw [T.braid_rect] at h
  simpa only [IsoA.refl, P.map_aid] using h

theorem shuttle_nat {Z' : C} (X Y : C) (f : Mor Z Z') :
    (X ◁ₐ f) ▷ₐ Y ≫ₐ (shuttle X Y Z').hom =
      (shuttle X Y Z).hom ≫ₐ X ◁ₐ Y ◁ₐ f := by
  rw [shuttle_hom, shuttle_hom, ← Mor.seq_assoc, tAssoc_nat, Mor.seq_assoc,
    Mor.seq_assoc, ← wl_seq, ← wl_seq, tBraid_nat]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat

/-!
## Two sides across a seam

The multiplication-side and catalytic-side cuts in a triple product.
Algebra on these sides in a valid fiber. In particular meet, monotonicity,
rank scaling. For joins we need only modularity of length.
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
open ArithmeticIntersections Filter
open scoped Topology Ac

variable {R : Arith} {K : Sky} {S : Seat R K}

namespace PeelFiber

variable {d e : ℝ} (W : PeelFiber R) (M : S.Seam d e)

set_option backward.isDefEq.respectTransparency.types false in
/-- The seam is valid also from the point of view of the chosen evaluation. -/
structure Cross : Prop where
  pos : 0 < M.m
  big_rank : rk M.N = M.m
  small_rank (F : Profile K.G) (hF : F.mass = d - e) : rk (M.multiplier F) = M.m
  big : W.sp ((S.t.T d).tensor (S.t.T e)) M.D ⊓
    W.sp _ (Sb.tensor ⊤ M.N) = ⊥
  small (F : Profile K.G) (hF : F.mass = d - e) :
    W.sp ((S.t.T d).tensor (S.t.T e)) M.D ⊓ W.sp _ ((M.multiplier F).tensor ⊤) = ⊥

variable (F : Profile K.G) (C : R.Bundle)

set_option backward.isDefEq.respectTransparency.types false in
theorem small_mono : Monotone (W.small M F C) :=
  fun _ _ h => W.tx.rect_mono le_rfl h

set_option backward.isDefEq.respectTransparency.types false in
theorem small_inf (y y') :
    W.small M F C (y ⊓ y') = W.small M F C y ⊓ W.small M F C y' :=
  W.tx.rect_inf ..

theorem small_rect (b : W.pred (S.t.T e)) (c : W.pred C) :
    W.small M F C (W.tx.rect b c) =
    W.map (tAssoc _ _ _).hom (W.tx.rect
      (W.tx.rect (W.sp _ (M.multiplier F)) b) c) :=
  (W.tx.assoc_rect ..).symm

theorem big_eq (x) :
    W.big M C x =
    W.map (shuttle _ _ _).hom (W.tx.rect x (W.sp (S.t.T e) M.N)) :=
  (shuttle_rect ..).symm

set_option backward.isDefEq.respectTransparency.types false in
theorem big_mono : Monotone (W.big M C) := by
  intro x x' h
  rw [big_eq, big_eq]
  exact W.toPP.map_mono _ (W.tx.rect_mono h le_rfl)

set_option backward.isDefEq.respectTransparency.types false in
theorem big_inf (x x') :
    W.big M C (x ⊓ x') = W.big M C x ⊓ W.big M C x' := by
  rw [big_eq, big_eq, big_eq, W.tx.inf_rect, W.toPP.map_hom_inf]

theorem big_rect (a : W.pred (S.t.T d)) (c : W.pred C) :
    W.big M C (W.tx.rect a c) =
    W.map (tAssoc _ _ _).hom (W.tx.rect (W.tx.rect a (W.sp (S.t.T e) M.N)) c) := by
  erw [big_eq, shuttle_rect_rect, W.tx.assoc_rect]

namespace Valid

variable {W} {w : ℝ} (v : W.Valid w)
include v

theorem len_small (y) :
    W.len (W.small M F C y) = rk (M.multiplier F) * W.len y :=
  v.len_rect ..

theorem len_big (x) : W.len (W.big M C x) = rk M.N * W.len x := by
  erw [big_eq, W.len.map_iso_hom, v.len_rect']

theorem gap_small (y y') :
    W.len.gap (W.small M F C y) (W.small M F C y') =
      rk (M.multiplier F) * W.len.gap y y' := by
  erw [RawPP.Length.gap, ← small_inf, v.len_small, v.len_small, ← mul_sub]
  rfl

theorem gap_big (x x') :
    W.len.gap (W.big M C x) (W.big M C x') = rk M.N * W.len.gap x x' := by
  erw [RawPP.Length.gap, ← big_inf, v.len_big, v.len_big, ← mul_sub]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
theorem small_top :
    W.small M F C ⊤ =
      W.tx.cyl12 C (W.sp ((S.t.T d).tensor (S.t.T e)) ((M.multiplier F).tensor ⊤)) := by
  rw [v.sp_rect, v.top, W.tx.cyl12_rect, W.tx.cyl_top]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
theorem big_top :
    W.big M C ⊤ =
      W.tx.cyl12 C (W.sp ((S.t.T d).tensor (S.t.T e)) (Sb.tensor ⊤ M.N)) := by
  rw [v.sp_rect, v.top, W.tx.cyl12_rect]
  rw [← W.tx.cyl_top, ← W.tx.rect_top, W.big_rect, W.tx.assoc_rect, W.tx.rect_top]

variable {M}

set_option backward.isDefEq.respectTransparency.types false in
theorem disj_small (cr : W.Cross M) (hF : F.mass = d - e) (y) :
    W.diagonal M C ⊓ W.small M F C y = ⊥ := by
  apply le_bot_iff.mp
  refine le_trans (inf_le_inf le_rfl (W.small_mono M F C le_top)) ?_
  rw [v.small_top, diagonal, ← W.tx.cyl12_inf, cr.small F hF, W.tx.cyl12_bot]

set_option backward.isDefEq.respectTransparency.types false in
theorem disj_big (cr : W.Cross M) (x) :
    W.diagonal M C ⊓ W.big M C x = ⊥ := by
  apply le_bot_iff.mp
  refine le_trans (inf_le_inf le_rfl (W.big_mono M C le_top)) ?_
  rw [v.big_top, diagonal, ← W.tx.cyl12_inf, cr.big, W.tx.cyl12_bot]

set_option backward.isDefEq.respectTransparency.types false in
theorem len_big_sup (cr : W.Cross M) (x) :
    W.len (W.diagonal M C ⊔ W.big M C x) =
      W.len (W.diagonal M C) + M.m * W.len x := by
  have h := W.len.sup_add_inf (W.diagonal M C) (W.big M C x)
  rw [v.disj_big C cr, W.len.bot, add_zero, v.len_big, cr.big_rank] at h
  exact h

end Valid
end PeelFiber
end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat

/-!
## Metric and lattice estimates for the peel defect
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
open ArithmeticIntersections Filter
open scoped Topology Ac

variable {R : Arith} {K : Sky} {S : Seat R K}

namespace PeelFiber.Valid

variable {W : PeelFiber R} {d e w : ℝ} {M : S.Seam d e} (v : W.Valid w)
variable (cr : W.Cross M) (F : Profile K.G) (C : R.Bundle)

include v cr

theorem defect_nonneg (x y) : 0 ≤ W.defect M F C x y :=
  div_nonneg (v.mono.gap_nonneg ..) cr.pos.le

set_option backward.isDefEq.respectTransparency.types false in
theorem defect_mono {x x' y y'} (hx : x ≤ x') (hy : y' ≤ y) :
    W.defect M F C x' y' ≤ W.defect M F C x y :=
  div_le_div_of_nonneg_right ((v.mono.gap_mono _ (W.small_mono M F C hy)).trans
    (v.mono.gap_antitone _ (sup_le_sup le_rfl (W.big_mono M C hx)))) cr.pos.le

set_option backward.isDefEq.respectTransparency.types false in
theorem defect_multiplier {F' : Profile K.G} (h : M.multiplier F ≤ M.multiplier F') (x y) :
    W.defect M F C x y ≤ W.defect M F' C x y :=
  div_le_div_of_nonneg_right
    (v.mono.gap_mono _ (W.tx.rect_mono (v.sp_mono _ h) le_rfl)) cr.pos.le

set_option backward.isDefEq.respectTransparency.types false in
theorem defect_left (x x' y) :
    W.defect M F C x y ≤ W.defect M F C x' y + W.len.gap x' x := by
  rw [defect, defect, div_le_iff₀ cr.pos, add_mul, div_mul_cancel₀ _ cr.pos.ne']
  apply (v.mono.gap_triangle _ (W.diagonal M C ⊔ W.big M C x') _).trans
  apply add_le_add le_rfl
  rw [mul_comm, ← cr.big_rank, ← v.gap_big M C, sup_comm, sup_comm _ (W.big M C x)]
  exact v.mono.gap_sup_right ..

theorem defect_right (hF : F.mass = d - e) (x y y') :
    W.defect M F C x y ≤ W.len.gap y y' + W.defect M F C x y' := by
  rw [defect, defect, div_le_iff₀ cr.pos, add_mul, div_mul_cancel₀ _ cr.pos.ne',
    mul_comm, ← cr.small_rank F hF, ← v.gap_small M F C]
  exact v.mono.gap_triangle ..

set_option backward.isDefEq.respectTransparency.types false in
theorem len_le (hF : F.mass = d - e) (x y) :
    W.len y ≤ W.len x + W.defect M F C x y := by
  rw [← sub_le_iff_le_add', defect, le_div_iff₀ cr.pos, W.len.gap_eq, v.len_big_sup C cr]
  have h := v.mono (sup_le_sup (le_refl (W.small M F C y))
    (le_sup_left (a := W.diagonal M C) (b := W.big M C x)))
  have ha := W.len.sup_add_inf (W.diagonal M C) (W.small M F C y)
  rw [v.disj_small F C cr hF, W.len.bot, add_zero, v.len_small, cr.small_rank F hF,
    sup_comm] at ha
  rw [ha] at h
  linarith

set_option backward.isDefEq.respectTransparency.types false in
omit cr in
theorem gap_small_sup (y y') :
    W.len.gap (W.small M F C (y ⊔ y')) (W.small M F C y ⊔ W.small M F C y') = 0 := by
  have h := W.small_mono M F C
  rw [RawPP.Length.gap,
    inf_eq_right.mpr (sup_le (h le_sup_left) (h le_sup_right)), sub_eq_zero]
  apply add_right_cancel (b := W.len (W.small M F C y ⊓ W.small M F C y'))
  rw [W.len.sup_add_inf, ← W.small_inf, v.len_small, v.len_small, v.len_small,
    v.len_small, ← mul_add, W.len.sup_add_inf, mul_add]

set_option backward.isDefEq.respectTransparency.types false in
theorem defect_sup (x x' y y') :
    W.defect M F C (x ⊔ x') (y ⊔ y') ≤ W.defect M F C x y + W.defect M F C x' y' := by
  unfold defect
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ cr.pos.le
  apply (v.mono.gap_triangle _ (W.small M F C y ⊔ W.small M F C y') _).trans
  rw [v.gap_small_sup, zero_add]
  refine le_trans ?_ (v.mono.gap_sup ..)
  apply v.mono.gap_antitone
  exact sup_le (sup_le_sup le_rfl (W.big_mono M C le_sup_left))
    (sup_le_sup le_rfl (W.big_mono M C le_sup_right))

omit v cr in
private theorem splice {L : Type*} [Lattice L] [OrderBot L] [IsModularLattice L]
    {D x y u : L} (hx : x ≤ u) (hy : y ≤ u) (h : D ⊓ u = ⊥) :
    (D ⊔ x) ⊓ (D ⊔ y) = D ⊔ (x ⊓ y) := by
  have hm : (D ⊔ y) ⊓ u = y := by
    rw [sup_comm, sup_inf_assoc_of_le _ hy, h, sup_bot_eq]
  rw [sup_inf_assoc_of_le _ le_sup_left]
  congr 1
  calc x ⊓ (D ⊔ y) = x ⊓ ((D ⊔ y) ⊓ u) := by
        rw [← inf_assoc, inf_eq_left.mpr (inf_le_left.trans hx)]
       _ = x ⊓ y := by rw [hm]

set_option backward.isDefEq.respectTransparency.types false in
theorem defect_inf (x x' y y') :
    W.defect M F C (x ⊓ x') (y ⊓ y') ≤ W.defect M F C x y + W.defect M F C x' y' := by
  unfold defect
  rw [W.small_inf, W.big_inf, ← add_div, ← splice (W.big_mono M C le_top)
    (W.big_mono M C le_top) (v.disj_big C cr ⊤)]
  exact div_le_div_of_nonneg_right (v.mono.gap_inf ..) cr.pos.le

end PeelFiber.Valid
end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat

/-!
## Scalar and specialization rules
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
open ArithmeticIntersections Filter
open scoped Topology Ac

variable {R : Arith} {K : Sky} {S : Seat R K}

namespace PeelFiber.Valid

variable {W : PeelFiber R} {d e w : ℝ} {M : S.Seam d e}
variable (v : W.Valid w) (cr : W.Cross M) (F : Profile K.G) (C : R.Bundle)

include v
section
variable (M)

theorem sp_diagonal :
    W.sp _ ((generic R).diagonal M C) = W.diagonal M C := by
  change W.sp ((S.t.T d).tensor (S.ET C e)) (R.genTensor.cyl12 C M.D) = _
  erw [TensorPP.cyl12, v.sp_map]
  exact congrArg (W.map _) (v.sp_cyl ((S.t.T d).tensor (S.t.T e)) C M.D)

theorem sp_small (y : (S.ET C e).Cut) :
    W.sp ((S.t.T d).tensor (S.ET C e)) ((generic R).small M F C y) =
      W.small M F C (W.sp (S.ET C e) y) :=
  v.sp_tx _ _ (M.multiplier F) y

theorem sp_big (x : (S.ET C d).Cut) :
    W.sp ((S.t.T d).tensor (S.ET C e)) ((generic R).big M C x) =
      W.big M C (W.sp (S.ET C d) x) := by
  rw [big_eq, big_eq]
  exact (v.sp_map _ _).trans (congrArg (W.map _) (v.sp_tx (S.ET C d) (S.t.T e) x M.N))

end
include cr

theorem defect_sp (x : (S.ET C d).Cut) (y : (S.ET C e).Cut) :
    W.defect M F C (W.sp (S.ET C d) x) (W.sp (S.ET C e) y) ≤
      w * (generic R).defect M F C x y := by
  rw [defect, defect, ← v.sp_small, ← v.sp_diagonal, ← v.sp_big, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ cr.pos.le
  exact gap_lift v.mono (W.sp _) (v.sp_mono _) w v.nonneg (v.len_sp _) _ _ _
    (by rw [v.sp_diagonal, v.sp_big, v.disj_big C cr])

set_option backward.isDefEq.respectTransparency.types false in
/-- Arbitrary scalar inputs tensored with fixed (window) coefficient. -/
theorem defect_rect
    (a : (S.t.T d).Cut) (b : (S.t.T e).Cut) (c : W.pred C) :
    W.defect M F C (W.tx.rect (W.sp (S.t.T d) a) c)
        (W.tx.rect (W.sp (S.t.T e) b) c) ≤
      W.len c * (gap ((M.multiplier F).tensor b) (M.D ⊔ a.tensor M.N) / M.m) := by
  let i (p : ((S.t.T d).tensor (S.t.T e)).Cut) :
      W.pred ((S.t.T d).tensor (S.ET C e)) :=
    W.map (tAssoc _ _ _).hom
      (W.tx.rect (W.sp ((S.t.T d).tensor (S.t.T e)) p) c)
  have hi : Monotone i := fun _ _ hp =>
    W.toPP.map_mono _ (W.tx.rect_mono (v.sp_mono _ hp) le_rfl)
  have hlen (p) : W.len (i p) = W.len c * rk p := by
    unfold i
    rw [W.len.map_iso_hom, mul_comm]
    exact v.len_rect _ _ _ _
  have hd : i M.D ≤ W.diagonal M C :=
    W.toPP.map_mono _ (W.tx.rect_le_cyl ..)
  have ht : i (a.tensor M.N) =
      W.big M C (W.tx.rect (W.sp (S.t.T d) a) c) := by rw [big_rect, ← v.sp_rect]
  rw [defect, small_rect, ← v.sp_rect, ← ht, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ cr.pos.le
  apply (v.mono.gap_antitone _ (sup_le_sup hd le_rfl)).trans
  exact gap_lift v.mono i hi _ (v.mono.nonneg c) hlen _ _ _ (by
    rw [ht]
    exact le_bot_iff.mp ((inf_le_inf hd le_rfl).trans (v.disj_big C cr _).le))

end PeelFiber.Valid
end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat

/-!
## Extension by a fourth factor
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.PeelTail

open scoped Ac

variable {C : Ac} [Tensor C] {P : PP C} (T : TensorPP P.toRawPP)
variable {X Y Z : C}

def tail (D : C) (p : P.pred (X ⊗ₒ Y ⊗ₒ Z)) : P.pred (X ⊗ₒ Y ⊗ₒ Z ⊗ₒ D) :=
  P.map (X ◁ₐ (tAssoc Y Z D).hom) (T.cyl12 D p)

theorem tail_cyl12 (Z D : C) (p : P.pred (X ⊗ₒ Y)) :
    tail T D (T.cyl12 Z p) = T.cyl12 (Z ⊗ₒ D) p :=
  (T.spectate X).cyl_assoc (X := Y) p Z D

theorem tail_rect (D : C) (a : P.pred X) (p : P.pred (Y ⊗ₒ Z)) :
    tail T D (T.rect a p) = T.rect a (T.cyl12 D p) := by
  rw [tail, T.cyl12_rect]
  have h := T.iso_rect (IsoA.refl X) (tAssoc Y Z D) a (T.cyl D p)
  simpa only [IsoA.refl, P.map_aid] using! h

theorem tail_cyl13 (Y D : C) (p : P.pred (X ⊗ₒ Z)) :
    tail T D (T.cyl13 Y p) = T.cyl13 Y (T.cyl12 D p) :=
  TensorPP.cyl12_lcyl (P := P.pull (tLeft X)) (Y := Z) (T.spectate X) Y D p

theorem tail_lcyl (X D : C) (p : P.pred (Y ⊗ₒ Z)) :
    tail T D (T.lcyl X p) = T.lcyl X (T.cyl12 D p) := by
  rw [← T.top_rect, tail_rect, T.top_rect]

theorem tail_inf (D : C) (p q : P.pred (X ⊗ₒ Y ⊗ₒ Z)) :
    tail T D (p ⊓ q) = tail T D p ⊓ tail T D q := by
  unfold tail
  rw [T.cyl12_inf]
  exact P.map_hom_inf ((IsoA.refl X).tensor _) _ _

theorem tail_sup (D : C) (p q : P.pred (X ⊗ₒ Y ⊗ₒ Z)) :
    tail T D (p ⊔ q) = tail T D p ⊔ tail T D q := by
  unfold tail TensorPP.cyl12
  rw [T.cyl_sup, P.map_sup, P.map_sup]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.PeelTail

/-!
## Coefficient expansion
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
open ArithmeticIntersections Filter
open scoped Topology Ac

variable {R : Arith} {K : Sky} {S : Seat R K}

namespace PeelFiber

open PeelTail

variable {d e : ℝ} (W : PeelFiber R) (M : S.Seam d e) (F : Profile K.G)
variable (C D : R.Bundle)

theorem diagonal_expand :
    W.diagonal M (C.tensor D) = tail W.tx D (W.diagonal M C) :=
  (tail_cyl12 ..).symm

theorem small_expand (y : W.pred (S.ET C e)) :
    W.small M F (C.tensor D) (W.tx.cyl12 D y) = tail W.tx D (W.small M F C y) :=
  (tail_rect ..).symm

theorem big_expand (x : W.pred (S.ET C d)) :
    W.big M (C.tensor D) (W.tx.cyl12 D x) = tail W.tx D (W.big M C x) := by
  unfold big
  erw [tail_inf, tail_cyl13, tail_lcyl, W.tx.cyl12_cyl]
  rfl

namespace Valid

variable {W} {w : ℝ} (v : W.Valid w)
include v

theorem len_tail {X Y Z : R.B} (p : W.pred (X ⊗ₒ Y ⊗ₒ Z)) :
    W.len (tail W.tx D p) = D.rank * W.len p := by
  unfold tail TensorPP.cyl12
  exact (W.len.map_iso_hom ((IsoA.refl X).tensor (tAssoc Y Z D)) _).trans
    ((W.len.map_iso_hom ..).trans (v.len_cyl ..))

theorem gap_tail {X Y Z : R.B} (p q : W.pred (X ⊗ₒ Y ⊗ₒ Z)) :
    W.len.gap (tail W.tx D p) (tail W.tx D q) = D.rank * W.len.gap p q := by
  erw [RawPP.Length.gap, ← tail_inf, v.len_tail, v.len_tail, ← mul_sub]
  rfl

theorem defect_expand (x : W.pred (S.ET C d)) (y : W.pred (S.ET C e)) :
    W.defect M F (C.tensor D) (W.tx.cyl12 D x) (W.tx.cyl12 D y) =
      D.rank * W.defect M F C x y := by
  erw [defect, defect, small_expand, big_expand, diagonal_expand, ← tail_sup,
    v.gap_tail, mul_div_assoc]

end Valid
end PeelFiber
end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat

/-!
## Generic fiber and triangle sides
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
open ArithmeticIntersections Filter
open scoped Topology Ac

variable {R : Arith} {K : Sky} {S : Seat R K}

namespace PeelFiber

theorem generic_rect (A B : R.Bundle) (p : A.Cut) (q : B.Cut) :
    (generic R).tx.rect (X := A) (Y := B) p q = p.tensor q :=
  R.genTensor_rect ..

theorem generic_valid (R : Arith) : (generic R).Valid 1 where
  nonneg := zero_le_one
  mono := fun _ _ _ h => rk_mono (show (_ : Sb _) ≤ _ from h)
  top _ := rfl
  sp_mono _ := monotone_id
  len_sp _ _ := (one_mul _).symm
  sp_map _ _ := rfl
  sp_rect A B p q := (generic_rect A B p q).symm
  len_rect A B p q := by
    rw [generic_rect]
    exact Sb.len_obj_tensor p (show B.Cut from q)

theorem generic_cyl12 (A B C : R.Bundle) (x : (A.tensor B).Cut) :
    (generic R).tx.cyl12 (X := A) (Y := B) C x =
      (tAssoc A.gen B.gen C.gen).hom.push ((tRight C.gen).sub x) := by
  have h : R.gen.map (tAssoc (C := R.B) A B C).hom =
      (tAssoc A.gen B.gen C.gen).hom := Arith.Bundle.map_tAssoc_hom ..
  change (R.gen.map _).push (R.genTensor.cyl _ _) = _
  erw [R.genTensor_cyl, h]
  rfl

theorem gen_shuttle (X Y Z : R.B) :
    R.gen.map (shuttle X Y Z).hom = (shuttle (R.gen X) (R.gen Y) (R.gen Z)).hom := by
  have a : R.gen.map (tAssoc X Z Y).hom = (tAssoc (R.gen X) (R.gen Z) (R.gen Y)).hom :=
    Arith.Bundle.map_tAssoc_hom X Z Y
  have b : R.gen.map (tBraid Z Y).hom = (tBraid (R.gen Z) (R.gen Y)).hom :=
    Arith.Bundle.map_tBraid_hom Z Y
  have w : R.gen.map (X ◁ₐ (tBraid Z Y).hom) =
      R.gen.map (aid X) ⊗ₐ R.gen.map (tBraid Z Y).hom :=
    Arith.Bundle.map_tensor X (Z ⊗ₒ Y) X (Y ⊗ₒ Z) (aid X) (tBraid Z Y).hom
  rw [shuttle_hom, R.gen.map_seq, a, w, b, R.gen.map_aid]
  rfl

end PeelFiber

namespace Seam
open PeelFiber

abbrev Triangle (S : Seat R K) (C : R.Bundle) (d e : ℝ) :=
  (S.t.T d).tensor (S.ET C e)

variable {d e : ℝ} (M : S.Seam d e) (F : Profile K.G) (C : R.Bundle)

/-- The cut to work modulo. -/
def wall : (Triangle S C d e).Cut :=
  (generic R).diagonal M C

/-- The catalytic lift. -/
def lift (x : (S.ET C d).Cut) : (Triangle S C d e).Cut :=
  (generic R).big M C x

theorem wall_eq :
    M.wall C = (tAssoc (S.t.T d).gen (S.t.T e).gen C.gen).hom.push (M.D.tensor ⊤) := by
  rw [Sb.tensor_top]
  exact generic_cyl12 ..

theorem lift_eq (x) :
    M.lift C x =
      (shuttle (S.t.T d).gen (S.t.T e).gen C.gen).hom.push (x.tensor M.N) := by
  erw [lift, big_eq, generic_rect]
  change (R.gen.map (shuttle _ _ _).hom).push _ = _
  erw [gen_shuttle]
  rfl

theorem defect_eq (x : S.Ecut C d) (y : S.Ecut C e) :
    M.defect F x y =
      gap ((M.multiplier F).tensor y.ofDual) (M.wall C ⊔ M.lift C x.ofDual) / M.m := by
  erw [defect, PeelFiber.defect, small, generic_rect]
  rfl

end Seam
end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat

/-!
## Coefficient change
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
open ArithmeticIntersections Filter
open scoped Topology Ac

variable {R : Arith} {K : Sky} {S : Seat R K}

namespace Seam

variable {d e : ℝ} (M : S.Seam d e) (F : Profile K.G) (C C' : R.Bundle)
variable (f : Mor C.gen C'.gen)

theorem wall_map :
    ((S.t.T d).gen ◁ₐ (S.t.T e).gen ◁ₐ f).push (M.wall C) ≤ M.wall C' := by
  rw [wall_eq, wall_eq, ← Mor.seq_push, ← tAssoc_nat, tMap_aid, Mor.seq_push, Sb.push_tensor,
    Mor.aid_push]
  exact Mor.push_mono _ (Sb.tensor_mono le_rfl le_top)

theorem lift_map (x) :
    ((S.t.T d).gen ◁ₐ (S.t.T e).gen ◁ₐ f).push (M.lift C x) =
      M.lift C' (((S.t.T d).gen ◁ₐ f).push x) := by
  rw [lift_eq, lift_eq, ← Mor.seq_push, ← shuttle_nat, Mor.seq_push, Sb.push_tensor,
    Mor.aid_push]

theorem defect_map (hm : 0 < M.m) (x : S.Ecut C d) (y : S.Ecut C e) :
    M.defect F (C := C')
        (OrderDual.toDual (((S.t.T d).gen ◁ₐ f).push x.ofDual))
        (OrderDual.toDual (((S.t.T e).gen ◁ₐ f).push y.ofDual)) ≤ M.defect F x y := by
  rw [defect_eq, defect_eq]
  apply div_le_div_of_nonneg_right _ hm.le
  refine le_trans ?_ (Mor.gap_push ((S.t.T d).gen ◁ₐ (S.t.T e).gen ◁ₐ f) ..)
  rw [Sb.push_tensor, Mor.aid_push, Mor.push_sup, M.lift_map]
  exact gap_anti_right (sup_le_sup (M.wall_map ..) le_rfl) _

end Seam
end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
