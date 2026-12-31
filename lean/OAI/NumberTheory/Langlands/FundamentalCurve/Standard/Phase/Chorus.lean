module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Double
public import OAI.NumberTheory.Langlands.ED.Scalar.Ambient

/-!
# Family vector of a sum
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase

open ED ArithmeticIntersections bip
open scoped Ac InnerProductSpace

variable {R : Arith} {s : Scalar R} (h : s.Valid)
variable [Division] {d e : Type} [Fintype d] [Fintype e]
    {A B : Diagram d R.B} {C : Diagram e R.B}

omit h [Division] in
lemma distribute {C : Ac} [SemTensor C]
    {X X' Y Y' Z W : C} (a : Mor X Y) (a' : Mor X' Y') (b : Mor Z W) :
    map (a ⊗ₐ b) (a' ⊗ₐ b) ≫ₐ ((tRight W).bipIso _ _).inv =
      ((tRight Z).bipIso _ _).inv ≫ₐ map a a' ⊗ₐ b := by
  apply ext_out
  case' h₁ => erw [inl_map_seq, AF.bipIso_inl_inv (tRight W) Y Y', AF.bipIso_inl_inv_seq (tRight Z) X X']
  case' h₂ => erw [inr_map_seq, AF.bipIso_inr_inv (tRight W) Y Y', AF.bipIso_inr_inv_seq (tRight Z) X X']
  all_goals dsimp only [tRight]; rw [← tMap_seq,← tMap_seq]; simp

include h
lemma duo_product {X Y} (a : s.Product A C X) (b : s.Product B C Y) :
    s.Product (duetD A B) C (duetD X Y) := by
  obtain ⟨i⟩ := a.splits
  obtain ⟨j⟩ := b.splits
  let e W V : IsoA (duetD X Y (W.sum V)) ((duetD A B W) ⊗ₒ C V) :=
    (bip.iso (i.iso trivial trivial) (j.iso trivial trivial)).trans
      ((tRight (C V)).bipIso _ _).symm
  refine ⟨duo_pencil h.effective a.pencil b.pencil,
    ⟨⟨fun W V => (e W V).hom, fun W V => (e W V).inv,
      fun _ _ _ _ => (e _ _).hom_inv, fun _ _ _ _ => (e _ _).inv_hom, ?_⟩⟩⟩
  intro W W' V V' hw hw' hv hv' f g
  dsimp only [e,duetD,IsoA.trans_hom,IsoA.symm_hom,bip.iso,Splitting.iso]
  rw [← Mor.seq_assoc,map_seq_map,i.natural hw hw' hv hv', j.natural hw hw' hv hv',
    ← map_seq_map,Mor.seq_assoc,Mor.seq_assoc]
  exact congrArg _ (distribute _ _ _)

lemma duo_rank : brank (duetD A B 0) = brank (A 0) + brank (B 0) :=
  s.additive_brank.bip h.effective _ _

lemma duo_horiz (a : s.Horizontal A) (b : s.Horizontal B) : s.Horizontal (duetD A B) :=
  ⟨duo_pencil h.effective a.pencil b.pencil,
    by rw [duo_rank h]; exact add_pos a.pos b.pos⟩

variable [PencilExtension.{0}] [R.Coherent]

lemma duo_gram (a : s.Horizontal A) (b : s.Horizontal B) (x y) :
    brank (duetD A B 0) * gram (duetD A B) x y =
      brank (A 0) * gram A x y + brank (B 0) * gram B x y := by
  have ha := (a.family h).isDegree
  have hb := (b.family h).isDegree
  have d := duo_horiz h a b
  have e : euler bdeg Set.univ (duetD A B) = euler bdeg Set.univ A + euler bdeg Set.univ B := by
    apply (d.family h).isDegree.eq_of_eval Upper.univ (ha.poly.add hb.poly)
    intro W hw
    rw [ha.eval hw, hb.eval hw, ← Complex.ofReal_add]
    exact congrArg _ (s.additive_bdeg.bip h.effective _ _).symm
  rw [← d.dxy_eq h x y 0,e,dxy_add,Pi.add_apply,a.dxy_eq h,b.dxy_eq h]

variable [Division.Laws]

lemma duo_pair (a : s.Horizontal A) (b : s.Horizontal B) (c : s.Horizontal C) (x y) :
    brank (duetD A B 0) * s.pair (duetD A B) C x y =
      brank (A 0) * s.pair A C x y + brank (B 0) * s.pair B C x y := by
  have i := a.product_cross h c
  have j := b.product_cross h c
  have k := duo_product h i j
  have g := duo_gram h (a.product c i) (b.product c j) (leftRow x) (rightRow y)
  rw [k.rank_zero,i.rank_zero,j.rank_zero] at g
  push_cast at g
  rw [(duo_horiz h a b).pair_eq h c k, a.pair_eq h c i, b.pair_eq h c j]
  apply mul_left_cancel₀ c.ne
  rw [mul_add]
  simpa only [mul_left_comm (brank (C 0) : ℂ), mul_assoc] using g

lemma duo_vec (a : s.Horizontal A) (b : s.Horizontal B) x :
    (brank (duetD A B 0) : ℂ) • s.vec (duetD A B) x =
      (brank (A 0) : ℂ) • s.vec A x + (brank (B 0) : ℂ) • s.vec B x := by
  refine h.ext_vec fun C c => ?_
  simp only [inner_add_right,inner_smul_right,h.inner_vec (duo_horiz h a b) c,h.inner_vec a c,h.inner_vec b c,duo_pair h a b c]

lemma same_vec (a : s.Horizontal A) (b : s.Horizontal B)
    (e : A.IsoOn B Set.univ) x : s.vec A x = s.vec B x := by
  classical
  rw [a.vec_compare h b e.compare x,markMatrix_id,rowAct_one]

lemma same_post {S : Ac} (m : AF S R.B) (D E : Diagram d S)
    (a : s.Horizontal ((duetD D E).post m))
    (b : s.Horizontal (duetD (D.post m) (E.post m))) x :
    s.vec ((duetD D E).post m) x = s.vec (duetD (D.post m) (E.post m)) x :=
  same_vec h a b (.mk (fun _ _ => m.bipIso _ _) (fun _ _ _ _ _ => m.bipIso_natural _ _)) _

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase
