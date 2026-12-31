module

public import OAI.NumberTheory.Langlands.OC.WindowBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.PrintCyl
import OAI.NumberTheory.Langlands.OC.BudgetApprox
import OAI.NumberTheory.Langlands.OC.MatBasic
public import OAI.NumberTheory.Langlands.PlacesBoxBound

/-!
# Window action from global approximants
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.OC

open ArithmeticIntersections
open scoped Ac

variable {s : Scale} {B : Base} (r : Realization s B)
  {F : LField} {v : Place F} {a b : ℝ}

namespace WindowProof

local notation "dur" => (-Arith.width a b)

private lemma sign : dur ≤ 0 := by simp [Arith.width]

section
variable {X Y Z W : Space s}

private structure Approx (a b : ℝ) (M : Mat X Y v.Comp) (N : Mat X Y F) : Prop where
  bd : M.AtMost 0
  good : N.Admissible
  dist : (M - N.atPlace v).AtMost (-Arith.width a b)

private lemma approx [AdeleBoxBound] (a b) {M : Mat X Y v.Comp}
    (g : X.grade = Y.grade) (h : M.AtMost 0) :
    ∃ N, Approx a b M N := by
  obtain ⟨N,_,hN,_,e⟩ := Mat.approx_one g v h (-Arith.width a b)
  exact ⟨_,h,hN.admissible,by simpa only [neg_sub] using e.neg⟩

variable {M M' : Mat X Y v.Comp} {N N' : Mat X Y F}

private lemma Approx.coeff (h : Approx a b M N) : (N.atPlace v).AtMost 0 := by
  simpa only [neg_sub, sub_add_cancel] using ((h.dist.mono sign).neg.add h.bd)

private lemma Approx.shift (h : Approx a b M N) (k : (M - M').AtMost dur) :
    Approx a b M' N :=
  ⟨by simpa only [neg_sub, sub_add_cancel] using ((k.mono sign).neg.add h.bd),
    h.good, by simpa only [neg_sub, sub_add_sub_cancel] using (k.neg.add h.dist)⟩

private lemma approxId (X : Space s) (a b : ℝ) (v : Place F) :
    Approx (v := v) a b (.id X) (.id X) :=
  ⟨Mat.atMost_ofFn _, (Mat.budget_id _ _).admissible,
    by rw [Mat.atPlace, Mat.map_id, sub_self]; exact Mat.atMost_zero _⟩

private lemma Approx.add (h : Approx a b M N) (k : Approx a b M' N') :
    Approx a b (M + M') (N + N') :=
  ⟨h.bd.add k.bd,h.good.add k.good, by
    rw [Mat.atPlace, Mat.map_add, ← sub_add_sub_comm]
    exact h.dist.add k.dist⟩

private lemma Approx.seq {P : Mat Y Z v.Comp} {Q : Mat Y Z F}
    (h : Approx a b M N) (k : Approx a b P Q) :
    Approx a b (M.seq P) (N.seq Q) := by
  refine ⟨(h.bd.seq k.bd).mono (zero_add _).le,h.good.seq k.good,?_⟩
  let S := N.atPlace v
  let T := Q.atPlace v
  have e : M.seq P - (N.seq Q).atPlace v =
      (M - S).seq P + S.seq (P - T) := by
    rw [Mat.atPlace, Mat.map_seq]
    change M.seq P - S.seq T = _
    rw [sub_eq_iff_eq_add, add_assoc, ← Mat.seq_add, sub_add_cancel,
      ← Mat.add_seq, sub_add_cancel]
  rw [e]
  exact ((h.dist.seq k.bd).mono (add_zero _).le).add
    ((h.coeff.seq k.dist).mono (zero_add _).le)

private lemma Approx.tensor {P : Mat Z W v.Comp} {Q : Mat Z W F}
    (h : Approx a b M N) (k : Approx a b P Q) :
    Approx a b (M.tensor P) (N.tensor Q) := by
  refine ⟨(h.bd.tensor k.bd).mono (zero_add _).le,h.good.tensor k.good,?_⟩
  let S := N.atPlace v
  let T := Q.atPlace v
  have e : M.tensor P - (N.tensor Q).atPlace v =
      (M - S).tensor P + S.tensor (P - T) := by
    rw [Mat.atPlace, Mat.map_tensor]
    change M.tensor P - S.tensor T = _
    rw [sub_eq_iff_eq_add, add_assoc, ← Mat.tensor_add, sub_add_cancel,
      ← Mat.add_tensor, sub_add_cancel]
  rw [e]
  exact ((h.dist.tensor k.bd).mono (add_zero _).le).add
    ((h.coeff.tensor k.dist).mono (zero_add _).le)

end

variable [PathAPI]
variable (X Y : Wire s)
  {M : Mat X.space Y.space v.Comp} {N N' : Mat X.space Y.space F}
local notation "w" => B.place F v

private lemma prints (h : Approx a b M N) :
    (w).Printable (r.obj X) (r.obj Y) (r.map X Y N) :=
  r.printable _ _ h.good h.coeff

private lemma eq_print (h : Approx a b M N) (k : Approx a b M N') :
    (w).printMap a b (r.obj X) (r.obj Y) (r.map X Y N) =
    (w).printMap a b (r.obj X) (r.obj Y) (r.map X Y N') := by
  have e : ((N - N').atPlace v).AtMost dur := by
    have e : (N - N').atPlace v = (M - N'.atPlace v) + -(M - N.atPlace v) := by
      rw [add_comm, neg_sub, sub_add_sub_cancel, eq_sub_iff_add_eq, Mat.atPlace, Mat.atPlace,
        Mat.atPlace, ← Mat.map_add, sub_add_cancel]
    rw [e]
    exact k.dist.add h.dist.neg
  have g := h.good.sub k.good
  have i := (r.good F).add (A := X) (B := Y) g k.good
  rw [sub_add_cancel] at i
  rw [i, Arith.Place.print_add _ _ (r.printable _ _ g (e.mono sign)) (prints r _ _ k),
    r.print_zero X Y g e, zero_add]

private lemma winSpec (h : Approx a b M N) : r.WinSpec v a b X Y M (r.win v a b X Y M) := by
  refine r.spec_of_exists _ _ _ _ _ _ ⟨(w).printMap _ _ _ _ (r.map X Y N), ?_⟩
  intro N' g e C i j sq
  have k := Approx.mk h.bd g e
  rw [eq_print r X Y h k]
  exact (prints r _ _ k).print_square _ _ _ sq

private lemma reprMap (h : Approx a b M N) :
    r.win v a b X Y M = (w).printMap a b (r.obj X) (r.obj Y) (r.map X Y N) :=
  Realization.WinSpec.eq_print r X Y (winSpec r X Y h) h.good (prints r _ _ h) h.dist

private lemma ker_lft (Z : Wire s) (h : Approx a b M N) :
    (r.win v a b (X.pair Z) (Y.pair Z) (Mat.tensor M (Mat.id _))).ker =
    (w).lft a b (r.obj X) (r.obj Z) (r.win v a b X Y M).ker := by
  have k := approxId Z.space a b v
  rw [reprMap r (X.pair Z) (Y.pair Z) (h.tensor k), reprMap r X Y h,
    (r.good F).tensor h.good k.good, (r.good F).id]
  change ((w).printMap a b ((r.obj X).tensor _) ((r.obj Y).tensor _)
    (r.map X Y N ▷ₐ (r.obj Z).gen)).ker = _
  rw [Arith.Place.print_lft _ _ _ _ _ (prints r _ _ h), Arith.Place.lftMap_ker]

private lemma ker_rgt (Z : Wire s) (h : Approx a b M N) :
    (r.win v a b (Z.pair X) (Z.pair Y) (Mat.tensor (Mat.id _) M)).ker =
    (w).rgt a b (r.obj Z) (r.obj X) (r.win v a b X Y M).ker := by
  have k := approxId Z.space a b v
  rw [reprMap r _ _ (k.tensor h), reprMap r X Y h, (r.good F).tensor k.good h.good,
    (r.good F).id]
  exact (congrArg Mor.ker (Arith.Place.print_rgt _ _ (r.obj Z) _ _ (prints r X Y h))).trans
    (Arith.Place.rgtMap_ker ..)

theorem laws [AdeleBoxBound] : r.WinLaw v a b where
  spec X Y M g hm := by
    obtain ⟨_,h⟩ := approx a b g hm
    exact winSpec r X Y h
  congr X Y M _ g hm e := by
    obtain ⟨_,h⟩ := approx a b g hm
    exact (reprMap r X Y h).trans (reprMap r X Y (h.shift e)).symm
  zero X Y M g hm := by
    obtain ⟨_,h⟩ := approx a b g (hm.mono sign)
    rw [reprMap r X Y h]
    apply r.print_zero X Y h.good
    simpa only [neg_sub, sub_add_cancel] using (h.dist.neg.add hm)
  id X := by
    rw [reprMap r X X (approxId ..), (r.good F).id, Arith.Place.print_aid]
  add X Y M N g hm hn := by
    obtain ⟨_,h⟩ := approx a b g hm
    obtain ⟨_,k⟩ := approx a b g hn
    rw [reprMap r _ _ (h.add k), reprMap r _ _ h, reprMap r _ _ k, (r.good F).add h.good k.good]
    exact Arith.Place.print_add _ _ (prints r _ _ h) (prints r _ _ k)
  seq X Y Z M N g g' hm hn := by
    obtain ⟨_,h⟩ := approx a b g hm
    obtain ⟨_,k⟩ := approx a b g' hn
    rw [reprMap r _ _ (h.seq k), reprMap r _ _ h, reprMap r _ _ k,
      (r.good F).seq h.good k.good]
    exact Arith.Place.print_seq _ _ (prints r _ _ h) (prints r _ _ k)
  ker_lft X Y Z M g hm := by
    obtain ⟨_,h⟩ := approx a b g hm
    exact ker_lft r X Y Z h
  ker_rgt X Y Z M g hm := by
    obtain ⟨_,h⟩ := approx a b g hm
    exact ker_rgt r Y Z X h
  sp z _ X Y N g h U := by
    have k : Approx a b (N.atPlace v) N :=
      ⟨h,g,by rw [sub_self]; exact Mat.atMost_zero _⟩
    rw [reprMap r _ _ k]
    exact z.print_sp_le _ _ (prints r _ _ k) le_rfl

end WindowProof

theorem proveWinAPI [PathAPI] [AdeleBoxBound] : WinAPI :=
  ⟨fun r _ _ _ _ => WindowProof.laws r⟩
end OAI.NumberTheory.Langlands.OC
