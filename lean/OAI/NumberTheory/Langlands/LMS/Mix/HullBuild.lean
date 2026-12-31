module

public import OAI.NumberTheory.Langlands.LMS.Mix.Link.HullTransfer
public import OAI.NumberTheory.Langlands.LMS.HullAPI

/-!
# Building the mixed system
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Mix

open Geometry.Langlands

open scoped Ac

universe u

variable {C : Ac.{u}} [Tensor C] [Rows C] [Rows.MixedData C]
  {A B : Row C} {X Y : Row (Mixed C)}

abbrev ob (X : Row (Mixed C)) : C := X.obj

abbrev iso (e : X.Iso Y) : IsoA (ob X) (ob Y) := e.toIsoA

theorem mass_ob (X : Row (Mixed C)) : mass (ob X) = X.dim := mass_eq_size _

theorem ob_ne (X : Row (Mixed C)) : ¬ IsZeroA (ob X) :=
  mass_pos.mp (by rw [mass_ob]; exact X.dim_pos)

theorem mixSupport_eq (X : Row (Mixed C)) : X.mixSupport = supp (ob X) := by
  ext g
  exact mem_supp.symm

theorem row_sep : X.Sep Y ↔ Sep (ob X) (ob Y) := by
  rw [Row.Sep, mixSupport_eq, mixSupport_eq]
  exact Finset.disjoint_coe

theorem sep_mul [IsLeftCancelMul (Rows.Grade C)] (A : Row C) (h : X.Sep Y) :
    (A.mix * X).Sep (A.mix * Y) :=
  row_sep.mpr ((row_sep.mp h).tensor A)

private def asRow {Z : C} (h : ¬ IsZeroA Z) : Row (Mixed C) :=
  ⟨Z, 1, Rows.MixedData.size_pos.mpr h⟩

theorem induction (P : Row (Mixed C) → Prop)
    (pure : ∀ A : Row C, P A.mix)
    (sum : ∀ A B : Row (Mixed C), P A → P B → A.Sep B → P (A + B))
    (iso : ∀ A B : Row (Mixed C), P A → A.Iso B → P B) (X) : P X := by
  induction n : (supp (ob X)).card using Nat.strong_induction_on generalizing X with
  | h n ih =>
    obtain ⟨g, hg⟩ := supp_nonempty (ob_ne X)
    obtain ⟨A, Y, rfl, hy, ⟨e⟩⟩ := peel hg
    by_cases hz : IsZeroA Y
    · exact iso _ _ (pure A) ⟨(drop _ hz).symm.trans e, Row.same ..⟩
    · have hlt : supp Y ⊂ supp (ob X) :=
        ⟨fun _ k => by rw [← supp_iso e]; exact mem_supp_bip.mpr (.inr k), fun k => hy (k hg)⟩
      have k := ih _ ((Finset.card_lt_card hlt).trans_eq n) (asRow hz) rfl
      have h : Sep A.obj Y := by simp [sep_iff, hy]
      exact iso _ _ (sum _ _ (pure A) k (row_sep.mpr h)) ⟨e, Row.same ..⟩

def norming (X : Row (Mixed C)) : PosReal := ⟨X.dim⁻¹, inv_pos.mpr X.dim_pos⟩

abbrev Point (S : LMS C) (X : Row (Mixed C)) :=
  Weight (norming X) (Space S (ob X))

theorem total_rk {S : LMS C} (x : Point S X) :
    X.dim * rk x = rk x.val :=
  mul_inv_cancel_left₀ X.dim_ne_zero _

theorem total_gap {S : LMS C} (x y : Point S X) :
    X.dim * gap x y = gap x.val y.val := by
  rw [Weight.gap_eq_mul]
  exact mul_inv_cancel_left₀ X.dim_ne_zero _

@[instance_reducible]
def system (S : LMS C) : LMS (Mixed C) where
  Pt := Point S
  complete _ _ := inferInstance
  cat _ _ := inferInstance
  mass X := by
    rw [Weight.mass_eq, Space.mass_eq, mass_ob]
    exact inv_mul_cancel₀ X.dim_ne_zero
  rk_zero _ := by simp [Weight.rk_def, Space.rk_zero]
  act e x := ⟨Space.tr (iso e) x.val⟩
  sum _ x y := ⟨Space.pair x.val y.val⟩
  mul x y := ⟨Space.mul x.val y.val⟩
  act_refl x := Weight.ext (Space.tr_refl x.val)
  act_trans e f x := Weight.ext (Space.tr_trans x.val (iso e) (iso f))
  act_zero e := Weight.ext (Space.tr_zero (iso e))
  act_sum e f _ x y := Weight.ext (Space.tr_pair x.val y.val (iso e) (iso f))
  act_sumAssoc _ _ x y z := Weight.ext (Space.tr_assoc x.val y.val z.val)
  act_sumComm _ x y := Weight.ext (Space.tr_swap x.val y.val)
  sum_zero_zero _ := Weight.ext Space.pair_zero
  act_mul e f x y := Weight.ext (Space.tr_mul x.val y.val (iso e) (iso f))
  act_mulAssoc x y z := Weight.ext (Space.assoc x.val y.val z.val)
  act_mulComm x y := Weight.ext (Space.mul_braid x.val y.val)
  act_oneMul x := Weight.ext (Space.one_mul x.val)
  act_mulOne x := Weight.ext (Space.mul_one x.val)
  act_sumMul _ x y z := Weight.ext (Space.pair_mul x.val z.val y.val)
  act_mulSum _ x y z := Weight.ext (Space.mul_pair x.val y.val z.val)
  mul_zero_zero _ _ := Weight.ext Space.mul_zero
  rk_act {_ Y} e x := by
    apply mul_left_cancel₀ Y.dim_ne_zero
    rw [total_rk, ← e.dim_eq, total_rk]
    exact Space.rk_tr (iso e) _
  act_shift e x t := Weight.ext (Space.tr_shift x.val (iso e) t)
  act_mono e x y h := Space.tr_mono (iso e) (Weight.val_le.mpr h)
  rk_sum _ x y := by rw [total_rk, total_rk, total_rk]; exact Space.rk_pair x.val y.val
  sum_shift _ x y t := Weight.ext (Space.pair_shift x.val y.val t)
  sum_sup _ x u y v := Weight.ext (Space.pair_sup x.val y.val u.val v.val)
  rk_mul {X Y} x y := by
    apply mul_left_cancel₀ (X * Y).dim_ne_zero
    rw [total_rk, Row.dim_mul]
    refine (Space.rk_mul (X := ob X) (Y := ob Y) x.val y.val).trans ?_
    rw [mass_ob, mass_ob, ← total_rk x, ← total_rk y]
    ring
  shift_mul x y t := Weight.ext (Space.shift_mul x.val y.val t)
  mul_sup_left x x' y := Weight.ext (Space.sup_mul x.val x'.val y.val)
  sum_interval {_ _} _ {x x' y z} h k := by
    obtain ⟨t, ht⟩ := Space.pair_interval (x := x.val) (x' := x'.val) (y := y.val)
      (z := z.val) h k
    exact ⟨⟨t⟩, Weight.ext ht⟩
  gap_shear {X} x y := by
    apply mul_left_cancel₀ X.dim_ne_zero
    rw [total_gap, ← mul_assoc, mul_two, ← Row.dim_sum (.refl X), total_gap]
    exact Space.gap_shear x.val y.val

variable (S : LMS C)

theorem cone [S.Cone] : (system S).Cone :=
  ⟨fun X => inferInstanceAs (BTCone (Point S X))⟩

theorem sum_surj (h : X.Same Y) (k : X.Sep Y) (z : system S h.sum) :
    ∃ x y, z = (system S).sum h x y := by
  obtain ⟨x, y, e⟩ := Space.pair_sep (row_sep.mp k) z.val
  exact ⟨⟨x⟩, ⟨y⟩, Weight.ext e⟩

def emb : S.Embedding (system S).unmix where
  toFun {A} x := ⟨Space.put S A x⟩
  dist_map {A} x y := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    refine (Weight.dist_sq (c := norming A.mix)
      (X := Space S A.obj) ⟨Space.put S A x⟩ ⟨Space.put S A y⟩).trans ?_
    change A.mix.dim⁻¹ * dist (Space.put S A x) (Space.put S A y) ^ 2 = _
    rw [Space.dist_sq_put, Row.dim_mix, inv_mul_cancel_left₀ A.dim_ne_zero]
  map_zero _ := Weight.ext Space.put_zero
  map_act e x := Weight.ext (Space.put_act x e)
  map_shift x t := Weight.ext (Space.put_shift x t)
  map_sum h x y := Weight.ext (Space.put_sum x y h)
  map_mul x y := Weight.ext (Space.put_mul x y)

theorem emb_surj (A : Row C) (z : system S A.mix) : ∃ x, emb S x = z := by
  obtain ⟨x, e⟩ := (Space.put S A).surjective z.val
  exact ⟨x, Weight.ext e⟩

variable {S}

theorem solar {T : LMS C} (R : Solar S T) :
    ∃ F : Solar (system S) (system T),
      ∀ {A} (x : S A), F (emb S x) = emb T (R x) := by
  let G := Link.ofSolar R
  refine ⟨{
    toFun x := ⟨G.lift x.val⟩
    dist_le := ?_
    dist_zero := ?_
    map_shift x t := Weight.ext (Link.lift_shift R x.val t)
    map_act e x := Weight.ext (G.lift_tr (iso e) x.val)
    map_sum _ x y := Weight.ext (G.lift_pair x.val y.val)
    map_mul x y := Weight.ext (G.lift_mul x.val y.val)
  }, fun x => Weight.ext (G.lift_put x)⟩
  · intro X x y
    change dist (α := Point T X) _ _ ≤ dist (α := Point S X) _ _
    rw [Weight.dist_eq, Weight.dist_eq]
    exact mul_le_mul_of_nonneg_left (Link.lift_dist_le R x.val y.val) (Real.sqrt_nonneg _)
  · intro X x
    change dist (α := Point T X) _ _ = dist (α := Point S X) _ _
    rw [Weight.dist_eq, Weight.dist_eq]
    exact congrArg (_ * ·) (Link.lift_dist_zero R x.val)

theorem extend (p : S.Section) :
    ∃ q : (system S).Section, ∀ A : Row C, q A.mix = emb S (p A) :=
  let F := Link.ofSection p
  ⟨{
    val X := ⟨F.lift (0 : Space S (ob X))⟩
    act e := Weight.ext (F.lift_tr (iso e) 0).symm
    sum {X Y} _ := Weight.ext (F.lift_pair (0 : Space S (ob X)) (0 : Space S (ob Y)))
    mul X Y := Weight.ext (F.lift_mul (0 : Space S (ob X)) (0 : Space S (ob Y)))
  }, fun A => Weight.ext (F.lift_put (p A))⟩

end OAI.NumberTheory.Langlands.LMS.Mix
