module

public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Ops
import OAI.NumberTheory.Transcendence.MixedTate.Cell.CohOps

/-! # Total cofiber of a square

Given a square of cells
```
   f
 A → B
a↓   ↓b
 C → D
   g
```
its total cofiber is the cone of `coneMap`. We identify the two possible orders.
When the sides towards `D` factor through a common cell `U`, we map the total
cofiber into the cone of `U ⟶ D`. We prove that the map is a quasi-isomorphism
(for pullback on cochains) when the inner square satisfies excision. This will
be useful for products of pairs.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.Cell

open FreeAbelianGroup (of)
open ZArrow

universe v u t

variable {K : Type u} [Category.{v} K] {A B C D U : Cell K}
variable (f : A ⟶ B) (g : C ⟶ D) (a : A ⟶ C) (b : B ⟶ D) (w : a ≫ g = f ≫ b)

open Sum
section
variable {P Q R S : Type}
local notation "flip" => Equiv.sumSumSumComm P Q R S
private theorem flip_ll (x : P) : flip (inl (inl x)) = inl (inl x) := rfl
private theorem flip_lr (x : Q) : flip (inl (inr x)) = inr (inl x) := rfl
private theorem flip_rl (x : R) : flip (inr (inl x)) = inl (inr x) := rfl
private theorem flip_rr (x : S) : flip (inr (inr x)) = inr (inr x) := rfl
end

attribute [local simp] flip_ll flip_lr flip_rl flip_rr

/-- Swap the order of taking the cones. The top-left vertex gets the Koszul sign. -/
def squareFlip :
    cone (coneMap f g a b w) ≅ cone (coneMap a b f g w.symm) :=
  diagIso (Equiv.sumSumSumComm A.ι B.ι C.ι D.ι)
    (Sum.rec (Sum.rec (fun _ => -of (𝟙 _)) (fun _ => of (𝟙 _)))
      (Sum.rec (fun _ => of (𝟙 _)) (fun _ => of (𝟙 _))))
    (Sum.rec (Sum.rec (fun _ => -of (𝟙 _)) (fun _ => of (𝟙 _)))
      (Sum.rec (fun _ => of (𝟙 _)) (fun _ => of (𝟙 _))))
    (by rintro ((_|_)|(_|_)) <;> rfl)
    (by rintro ((_|_)|(_|_)) ((_|_)|(_|_)) <;> simp)
    (by rintro ((_|_)|(_|_)) <;> simp; exact neg_neg _)
    (by rintro ((_|_)|(_|_)) <;> simp; exact neg_neg _)

variable (u : U ⟶ D) (p : B ⟶ U) (q : C ⟶ U)

/-- Comparison with the outer cone, when both final arrows factor compatibly through `U`. -/
def squareToCone (h : a ≫ q = f ≫ p) (hb : p ≫ u = b) (hg : q ≫ u = g) :
    cone (coneMap f g a b w) ⟶ cone u where
  f := Sum.rec
    (Sum.rec (fun _ _ => 0) (fun i => Sum.rec (p.f i) (fun _ => 0)))
    (Sum.rec (fun i => Sum.rec (q.f i) (fun _ => 0))
      (fun i => Sum.rec (fun _ => 0) (delta D.X i)))
  f_deg := by
    rintro ((i|i)|(i|i)) (j|j) ne <;> try rfl
    · exact p.f_deg i j (by simpa using ne)
    · exact q.f_deg i j (by simpa using ne)
    · exact delta_of_ne _ (ne_of_apply_ne _ ne)
  comm := by
    rintro ((i|i)|(i|i)) (j|j) <;>
      simp only [cone_ι, Fintype.sum_sum_type, cone_X_inl, cone_X_inr,
        coneMap_f_inl_inl, coneMap_f_inl_inr, coneMap_f_inr_inl, coneMap_f_inr_inr,
        ZArrow.comp_zero, ZArrow.zero_comp, Finset.sum_const_zero, zero_add, add_zero,
        delta_comp, comp_delta, cone_d_inl_inl, cone_d_inl_inr, cone_d_inr_inl,
        cone_d_inr_inr, comp_neg, neg_comp, Finset.sum_neg_distrib, neg_zero, neg_inj]
    · change 0 = -(f ≫ p).f i j + (a ≫ q).f i j
      rw [h, neg_add_cancel]
    · exact p.comm i j
    · exact congrArg (fun x => x.f i j) hb
    · exact q.comm i j
    · exact congrArg (fun x => x.f i j) hg

variable (h : a ≫ q = f ≫ p) (hb : p ≫ u = b) (hg : q ≫ u = g)

theorem inCone_squareToCone :
    inCone _ ≫ squareToCone f g a b w u p q h hb hg =
      coneMap g u q (𝟙 D) (by rw [hg, Category.comp_id]) := by
  ext (i|i) (j|j) <;> rw [inCone_comp_f] <;> rfl

theorem squareFlip_squareToCone :
    (squareFlip f g a b w).hom ≫ squareToCone a b f g w.symm u q p h.symm hg hb =
      squareToCone f g a b w u p q h hb hg := by
  ext i j
  unfold squareFlip
  rw [(diagIso_hom_row _ _ _ _ _ _ _ _).comp_entry]
  rcases i with ((_ | _) | (_ | _)) <;> simp [squareToCone]

variable (P : Kᵒᵖ ⥤ Cx.{t})

private theorem qp_id (M : Cell K) : (pull P (𝟙 M)).Qiso :=
  Cx.iso_qiso (pullIso P (Iso.refl M))

private theorem qp_comp {j : A ⟶ B} {k : B ⟶ C}
    (hj : (pull P j).Qiso) (hk : (pull P k).Qiso) :
    (pull P (j ≫ k)).Qiso := by
  rw [pull_comp]
  exact hj.comp hk

private theorem qp_cancel {j : A ⟶ B} {k : B ⟶ C}
    (hj : (pull P j).Qiso) (hk : (pull P (j ≫ k)).Qiso) :
    (pull P k).Qiso := by
  rw [pull_comp] at hk
  exact hj.cancel_left hk

private theorem qp_horiz (hf : (pull P f).Qiso) (hq : (pull P q).Qiso) :
    (pull P (squareToCone f g a b w u p q h hb hg)).Qiso := by
  apply qp_cancel P (j := inCone _)
  · exact (coneLES P _).bijective_f_iff.mpr ((qiso_pull_iff ..).mp hf)
  · rw [inCone_squareToCone]
    exact qiso_pull_coneMap P _ _ _ _ _ hq (qp_id P D)

private theorem qp_vert (ha : (pull P a).Qiso) (hp : (pull P p).Qiso) :
    (pull P (squareToCone f g a b w u p q h hb hg)).Qiso := by
  rw [← squareFlip_squareToCone]
  exact qp_comp P (Cx.iso_qiso (pullIso P (squareFlip ..)))
    (qp_horiz _ _ _ _ _ _ _ _ _ _ _ P ha hp)

/-- Transfer an excision square to the cofiber comparison. -/
theorem qiso_pull_squareToCone
    (exc : (pull P (coneMap f q a p h)).Qiso) :
    (pull P (squareToCone f g a b w u p q h hb hg)).Qiso := by
  have w' : 𝟙 C ≫ g = q ≫ u := by rw [Category.id_comp, hg]
  let toMiddle := coneMap (coneMap f g a b w) (coneMap q g (𝟙 C) u w')
    (coneMap f q a p h) (𝟙 _) (by rw [coneMap_comp]; simp [hb])
  have factor : squareToCone f g a b w u p q h hb hg =
      toMiddle ≫ squareToCone q g (𝟙 C) u w' u (𝟙 U) q (by simp) (by simp) hg := by
    ext ((i|i)|(i|i)) (j|j) <;>
      simp only [toMiddle, comp_f, squareToCone, id_f,
        cone_ι, Fintype.sum_sum_type, cone_X_inl, cone_X_inr,
        coneMap_f_inl_inl, coneMap_f_inl_inr, coneMap_f_inr_inl, coneMap_f_inr_inr,
        ZArrow.comp_zero, ZArrow.zero_comp, Finset.sum_const_zero, zero_add, add_zero,
        delta_comp, comp_delta]
  rw [factor]
  exact qp_comp P
    (qiso_pull_coneMap P _ _ _ _ _ exc (qp_id P _))
    (qp_vert _ _ _ _ _ _ _ _ _ _ _ P (qp_id P _) (qp_id P _))

end OAI.NumberTheory.Transcendence.Cell
