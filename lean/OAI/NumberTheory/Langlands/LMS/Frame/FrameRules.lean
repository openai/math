module

public import OAI.NumberTheory.Langlands.LMS.Frame
import OAI.NumberTheory.Langlands.LMS.Four
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Frame rules

These are diagram identities. We pull structural actions to the outside;
the remaining row isomorphism identities are symmetric monoidal coherence
(and distributivity across biproducts).
-/

namespace OAI.NumberTheory.Langlands.LMS.Frame

open scoped Ac

variable {C : Ac} [Tensor C] [Rows C] {S : LMS C}
  {A B D E F : Row C}

theorem by_actions {e f : A.Iso B} {x : S A} (h : e = f) : S.act e x = S.act f x := h ▸ rfl

theorem mul_act_l (e : A.Iso B) (x : S A) (y : S D) :
    S.mul (S.act e x) y = S.act (e.mul (.refl D)) (S.mul x y) := by simp [S.act_mul]

theorem mul_act_r (e : A.Iso B) (x : S D) (y : S A) :
    S.mul x (S.act e y) = S.act ((Row.Iso.refl D).mul e) (S.mul x y) := by simp [S.act_mul]

local macro "traceIso" : tactic =>
  `(tactic|
    (apply Row.Iso.ext_iso
     dsimp only [Row.Iso.four, Row.Iso.trans, Row.Iso.symm,
       Row.Iso.mul, Row.Iso.refl, Row.Iso.mulAssoc, Row.Iso.mulComm,
       Row.Iso.oneMul, Row.Iso.mulOne, Row.obj_mul, Row.obj_one]
     strings))

theorem via_trans (e : A.Iso B) (f : B.Iso E) (x : S (A * D)) :
    via (e.trans f) x = via f (via e x) := by
  rw [via, via, via, ← S.act_trans]
  apply by_actions; traceIso

theorem more_via (E) (e : A.Iso B) (x : S (A * D)) :
    more E (via e x) = via e (more E x) := by
  simp only [more, pad, via, mul_act_l, ← S.act_trans]
  apply by_actions; traceIso

local macro "packAct" : tactic => `(tactic| simp only
  [via, weave, again, more, rename, pad, mul_act_l, mul_act_r, ← LMS.act_trans])

theorem via_refl {A D} (x : S (A * D)) : via (.refl A) x = x := by
  conv_rhs => rw [← S.act_refl x]
  apply by_actions; traceIso

theorem again_via {A B D} (E) (e : Row.Iso A B) (x : S (A * D)) :
    again E (via e x) = via e (again E x) := by
  packAct
  apply by_actions; traceIso

theorem via_mul {A B A' B' D E} (e : Row.Iso A A') (f : Row.Iso B B')
    (x : S (A * D)) (y : S (B * E)) :
    via (e.mul f) (weave x y) = weave (via e x) (via f y) := by
  packAct
  apply by_actions; traceIso

theorem rename_weave {A B D E D' E'} (e : Row.Iso D D') (f : Row.Iso E E')
    (x : S (A * D)) (y : S (B * E)) :
    rename (e.mul f) (weave x y) = weave (rename e x) (rename f y) := by
  packAct
  apply by_actions; traceIso

theorem via_mulAssoc {A B K D E F} (x : S (A * D)) (y : S (B * E)) (z : S (K * F)) :
    rename (.mulAssoc ..) (via (.mulAssoc ..) (weave (weave x y) z)) = weave x (weave y z) := by
  packAct
  rw [← S.act_mulAssoc x y z, ← S.act_trans]
  apply by_actions; traceIso

theorem via_mulComm {A B D E} (x : S (A * D)) (y : S (B * E)) :
    rename (.mulComm ..) (via (.mulComm ..) (weave x y)) = weave y x := by
  packAct
  rw [← S.act_mulComm x y, ← S.act_trans]
  apply by_actions; traceIso

theorem entangle {A B} (x : S (A * B)) :
    rename (.mulComm B A) (weave x (S.act (.mulComm ..) x)) =
      S.act (.swapLeft A B) (S.mul x x) := by
  conv_rhs =>
    rw [← S.act_mulComm x x]
  packAct
  apply by_actions
  unfold Row.Iso.swapLeft
  traceIso

theorem unroll {A D} (x : S (A * D)) :
    S.act (.mulAssoc ..) (rename (.mulOne D) (weave x (0 : S (D * 1)))) = again D x := by
  rw [← S.act_zero (Row.Iso.mulOne D).symm]
  packAct
  apply by_actions; traceIso

theorem via_oneMul {A D} (x : S (A * D)) :
    rename (.oneMul D) (via (.oneMul A) (weave 0 x)) = x := by
  rw [← S.act_zero (Row.Iso.mulOne 1).symm]
  conv_rhs => rw [← S.act_oneMul x]
  packAct
  apply by_actions; traceIso

theorem via_mulOne {A D} (x : S (A * D)) :
    rename (.mulOne D) (via (.mulOne A) (weave x 0)) = x := by
  rw [← S.act_zero (Row.Iso.mulOne 1).symm]
  conv_rhs => rw [← S.act_mulOne x]
  packAct
  apply by_actions; traceIso

theorem swap {A D E} (x : S (A * D)) (y : S (A * E)) : Match x y → Match y x := by
  intro h
  unfold Match at *
  rw [again, h, again]
  conv_lhs => rw [← S.act_refl (more D y)]
  rw [rename, rename, ← S.act_trans]
  apply by_actions; traceIso

theorem weave_pad {A B} (D E) (x : S A) (y : S B) :
    weave (pad D x) (pad E y) = pad (D * E) (S.mul x y) := by
  rw [weave, pad, pad, S.act_four, S.mul_zero_zero, pad]

theorem more_weave {A B D E} (D' E') (x : S (A * D)) (y : S (B * E)) :
    more (D' * E') (weave x y) = rename (.four ..) (weave (more D' x) (more E' y)) := by
  packAct
  rw [← S.act_four x y, ← S.act_trans, S.mul_zero_zero]
  apply by_actions; traceIso

theorem again_weave {A B D E} (D' E') (x : S (A * D)) (y : S (B * E)) :
    again (D' * E') (weave x y) = rename (.four ..) (weave (again D' x) (again E' y)) := by
  rw [again, more_weave, again, again, ← rename_weave]
  simp only [rename, ← S.act_trans]
  apply by_actions; traceIso

theorem via_injection {X Y : Type*} (f : X → Y) (hi : Function.Injective f)
    {a b : X} {a' b' : Y} (ha : a' = f a) (hb : b' = f b) : a' = b' ↔ a = b := by
  rw [ha, hb, hi.eq_iff]

theorem rename_match {A D E F} (e : Row.Iso D F) (x : S (A * D)) (y : S (A * E)) :
    Match (rename e x) y ↔ Match x y := by
  unfold Match
  apply via_injection (rename (e.mul (.refl E))) (rename_iso A _).injective
  · packAct
    apply by_actions; traceIso
  · packAct
    rw [← S.act_zero e, mul_act_r, ← S.act_trans]
    apply by_actions; traceIso

/-- Exchange two trailing frames. -/
def turn (A E F : Row C) : ((A * E) * F).Iso ((A * F) * E) :=
  (Row.Iso.mulAssoc ..).trans (((Row.Iso.refl A).mul (.mulComm ..)).trans (Row.Iso.mulAssoc ..).symm)

theorem turn_zero (x : S A) (E F : Row C) :
    S.act (turn A E F) (S.mul (S.mul x 0) 0) = S.mul (S.mul x 0) 0 := by
  rw [turn, S.act_trans, S.act_mulAssoc, S.act_trans, S.act_mul, S.act_mulComm,
    S.act_refl, ← S.act_mulAssoc, S.act_symm_act]

theorem more_match {A D E} (F) (x : S (A * D)) (y : S (A * E)) :
    Match (more F x) y ↔ Match x y := by
  unfold Match
  apply via_injection (rename (turn D E F) ∘ more F)
    ((rename_iso A _).comp (more_iso A _ _)).injective
  · rw [Function.comp_apply]
    packAct
    rw [← turn_zero x E F, ← S.act_trans]
    apply by_actions
    unfold turn
    traceIso
  · rw [Function.comp_apply]
    packAct
    rw [← S.mul_zero_zero D F, ← S.act_mulAssoc y, ← S.act_trans]
    apply by_actions
    unfold turn
    traceIso

section

open bip in
theorem swap_desc {C : Ac} (X Y : C) : (bip.swap X Y).hom = desc inr inl := by
  apply ext_out <;> apply ext_in <;> simp [bip.swap]

open bip in
theorem assoc_desc {C : Ac} (X Y Z : C) :
    (assoc X Y Z).hom = desc (desc inl (inl ≫ₐ inr)) (inr ≫ₐ inr) := by
  repeat' apply ext_out
  repeat' apply ext_in
  all_goals simp [bip.assoc]

omit [Rows C] in
theorem merge_seq {P P' P'' Q Q' Q'' T : C} (a : Mor P P') (a' : Mor P' P'')
    (b : Mor Q Q') (b' : Mor Q' Q'') (g : Mor (P'' ⊗ₒ Q'') T) :
    a ⊗ₐ b ≫ₐ a' ⊗ₐ b' ≫ₐ g = (a ≫ₐ a') ⊗ₐ (b ≫ₐ b') ≫ₐ g := by rw [tMap_seq, Mor.seq_assoc]

-- Source biproduct. Compare one summand at a time and push its inclusion
-- through inverse distributivity (a coproduct desc with tensored inclusions).
local macro "slice" : tactic => `(tactic|
  (apply by_actions
   apply Row.Iso.ext
   dsimp only [Row.Iso.four, Row.Iso.trans, Row.Iso.symm,
     Row.Iso.mul, Row.Iso.refl, Row.Iso.mulAssoc, Row.Iso.mulComm,
     Row.Iso.sum, Row.Iso.sumAssoc, Row.Iso.sumComm, Row.Iso.shear,
     Row.Iso.sumMul, Row.Iso.mulSum, Row.obj_mul, Row.obj_sum,
     IsoA.refl, IsoA.trans, IsoA.symm, IsoA.tensor, bip.iso,
     AF.bipIso, tRight, tLeft]
   repeat' apply bip.ext_out
   all_goals simp only [Mor.seq_assoc, Mor.aid_seq, Mor.seq_aid,
     bip.inl_desc_seq, bip.inr_desc_seq, bip.inl_desc, bip.inr_desc,
     bip.inl_map_seq, bip.inr_map_seq, bip.inl_map, bip.inr_map,
     bip.inl_shear_hom, bip.inr_shear_hom, bip.inl_shear_hom_seq, bip.inr_shear_hom_seq,
     swap_desc, assoc_desc, ← tMap_seq, merge_seq]))

theorem via_sum {A B A' B' D} (e : Row.Iso A A') (f : Row.Iso B B') (h : A.Same B)
    (x : S (A * D)) (y : S (B * D)) :
    via (e.sum f h) (both h x y) = both (h.via e f) (via e x) (via f y) := by
  unfold via both
  rw [← S.act_sum _ _ (h.mul .rfl), ← S.act_trans, ← S.act_trans]
  slice

theorem rotate (e : A.Iso B) {x : S A} {y : S B} (h : x = S.act e.symm y) : S.act e x = y := by
  rw [h, S.act_act_symm]

theorem factor_l (h : A.Same B) (x : S A) (y : S B) (z : S D) :
    S.mul (S.sum h x y) z =
      S.act (Row.Iso.sumMul h D).symm (S.sum (h.mul .rfl) (S.mul x z) (S.mul y z)) := by
  rw [← S.act_sumMul, S.act_symm_act]

theorem via_sumMul {A B K D E} (h : Row.Same A B)
    (x : S (A * D)) (y : S (B * D)) (z : S (K * E)) :
    via (.sumMul h K) (weave (both h x y) z) = both (h.mul .rfl) (weave x z) (weave y z) := by
  apply rotate
  unfold both weave
  rw [mul_act_l, factor_l, ← S.act_sum _ _ ((h.mul (.refl D)).mul .rfl)]
  simp only [← S.act_trans]
  slice <;> strings

theorem factor_r (h : B.Same D) (x : S A) (y : S B) (z : S D) :
    S.mul x (S.sum h y z) =
      S.act (Row.Iso.mulSum A h).symm (S.sum ((Row.Same.refl A).mul h) (S.mul x y) (S.mul x z)) := by
  rw [← S.act_mulSum, S.act_symm_act]

theorem via_mulSum {A B K D E} (h : Row.Same B K)
    (x : S (A * D)) (y : S (B * E)) (z : S (K * E)) :
    via (.mulSum A h) (weave x (both h y z)) =
      both ((Row.Same.refl A).mul h) (weave x y) (weave x z) := by
  apply rotate
  unfold both weave
  rw [mul_act_r, factor_r, ← S.act_sum _ _ ((Row.Same.refl (A * D)).mul (h.mul .rfl))]
  simp only [← S.act_trans]
  slice <;> strings

theorem more_both {A B D} (E) (h : Row.Same A B) (x : S (A * D)) (y : S (B * D)) :
    more E (both h x y) = both h (more E x) (more E y) := by
  unfold both more pad
  rw [mul_act_l, factor_l, ← S.act_sum _ _ ((h.mul (.refl D)).mul .rfl)]
  simp only [← S.act_trans]
  slice <;> strings

theorem again_both {A B D} (E) (h : Row.Same A B) (x : S (A * D)) (y : S (B * D)) :
    again E (both h x y) = both h (again E x) (again E y) := by
  rw [again, more_both, again, again]
  unfold both rename
  rw [← S.act_sum _ _ (h.mul (.refl (D * E))), ← S.act_trans, ← S.act_trans]
  slice

theorem via_sumComm {A B D} (h : Row.Same A B) (x : S (A * D)) (y : S (B * D)) :
    via (.sumComm h) (both h x y) = both h.symm y x := by
  unfold via both
  rw [← S.act_sumComm (h.mul (.refl D)), ← S.act_trans, ← S.act_trans]
  slice

theorem via_shear {A D} (z : S ((Row.Same.refl A).sum * D)) :
    S.act (.sumMul ..) (via (.shear (.refl A) (aid _)) z) =
      S.act (.shear (.refl (A * D)) (aid _)) (S.act (.sumMul ..) z) := by
  apply rotate
  unfold via
  conv_lhs => rw [← S.act_symm_act (.sumMul ..) z]
  rw [← S.act_trans ((Row.Iso.sumMul ..).symm), ← S.act_trans (.shear ..)]
  slice
  rw [add_tMap]

theorem cut_l (e : A.Iso B) (h : A.Same D) (x : S A) (z : S D) :
    S.sum (e.same.symm.trans h) (S.act e x) z =
      S.act (e.sum (.refl D) h) (S.sum h x z) := by simp [S.act_sum]

theorem cut_r (e : A.Iso B) (h : D.Same A) (z : S D) (x : S A) :
    S.sum (h.trans e.same) z (S.act e x) =
      S.act ((Row.Iso.refl D).sum e h) (S.sum h z x) := by simp [S.act_sum]

theorem via_sumAssoc {A B K D} (h : Row.Same A B) (k : Row.Same B K)
    (x : S (A * D)) (y : S (B * D)) (z : S (K * D)) :
    via (.sumAssoc h k) (both (h.sumLeft k) (both h x y) z) =
      both (h.sumRight k) x (both k y z) := by
  have p := h.mul (.refl D)
  have q := k.mul (.refl D)
  unfold via both
  rw [cut_l _ (p.sumLeft q), cut_r _ (p.sumRight q), ← S.act_sumAssoc p q]
  simp only [← S.act_trans]
  slice

end

public theorem rules (S : LMS C) : Rules S where
  swap := swap
  more_match := more_match
  rename_match := rename_match
  more_via := more_via
  again_via := again_via
  more_both := more_both
  again_both := again_both
  rename_weave := rename_weave
  more_weave := more_weave
  again_weave := again_weave
  weave_pad := weave_pad
  unroll := unroll
  entangle := entangle
  via_refl := via_refl
  via_trans := via_trans
  via_sum := via_sum
  via_sumAssoc := via_sumAssoc
  via_sumComm := via_sumComm
  via_mul := via_mul
  via_mulAssoc := via_mulAssoc
  via_mulComm := via_mulComm
  via_oneMul := via_oneMul
  via_mulOne := via_mulOne
  via_sumMul := via_sumMul
  via_mulSum := via_mulSum
  via_shear := via_shear

end OAI.NumberTheory.Langlands.LMS.Frame
