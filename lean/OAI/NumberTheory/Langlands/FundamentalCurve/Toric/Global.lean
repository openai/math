module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Axes
public import OAI.NumberTheory.Langlands.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
public import OAI.NumberTheory.Langlands.TensorSbBasic
public import OAI.NumberTheory.Langlands.Length.LengthBasic
public import OAI.NumberTheory.Langlands.AFBasic

/-!
# Generic matrix screen
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open CategoryTheory.Langlands


open OC Filter

/-- Scalar rank and budget inputs to the generic screen. -/
class RawAPI : Prop where
  admission (s) (F : LField) : Admission (s := s) (R := F) Mat.Admissible
  adm {s} {X Y : Space s} {F : LField} {A : Mat X Y F} :
    FairCost A → A.Admissible
  rank {s} {B : Base} [B.Valid] (r : Realization s B) (X) :
    (r.obj X).rank = X.space.rank
  same {s} {B : Base} [B.Valid] (r : Realization s B) {F : LField}
    (X Y Z : Wire s) {A : Mat X.space Y.space F} {C : Mat X.space Z.space F} :
    A.Admissible → C.Admissible → (∀ᶠ i in s.U, (A i).rank = (C i).rank) →
      B.R.rank (r.map X Y A).range.obj = B.R.rank (r.map X Z C).range.obj
  onto {s} {B : Base} [B.Valid] (r : Realization s B) {F : LField}
    (X Y : Wire s) {A : Mat X.space Y.space F} :
    A.Admissible → (∀ᶠ i in s.U, (A i).rank = Fintype.card (Y.space.basis i)) →
      (r.map X Y A).range = ⊤

variable [RawAPI] {s : Scale} {B : Base} [B.Valid]
  (r : Realization s B) (F : LField)

lemma FairCost.adm {X Y : Space s} {K : LField} {A : Mat X Y K} (h : FairCost A) :
    A.Admissible := RawAPI.adm h

lemma Paid.adm {X Y : Space s} {K : LField} {A : Mat X Y K} {b} (h : Paid A b) :
    A.Admissible := h.fair.adm

@[implicit_reducible]
def gLect : Lectern s F B.R.G where
  obj X := (r.obj X).gen
  ok := Mat.Admissible
  admission := RawAPI.admission s F
  mp := r.map
  congr _ _ := (r.good F).congr
  id := (r.good F).id
  seq _ _ _ := (r.good F).seq
  add _ _ := (r.good F).add
  len _ U := B.R.rank U.obj
  dur := 1
  total X := ((len B.R.G).sb_top _).trans ((RawAPI.rank r X).trans (one_mul _).symm)
  bottom _ := (len B.R.G).sb_bot _
  strictly _ := (len_faithful B.R.G).sb_strictMono _
  push := (len B.R.G).sb_push_add

open scoped Ac

omit [RawAPI] [B.Valid] in
lemma tensor_map (X Y X' Y' : Wire s)
    {A : Mat X.space Y.space F} {A' : Mat X'.space Y'.space F}
    (h : A.Admissible) (h' : A'.Admissible) :
    r.map (X.pair X') (Y.pair Y') (A.tensor A') =
      r.map X Y A ⊗ₐ r.map X' Y' A' :=
  (r.good F).tensor h h'

@[implicit_reducible]
def gView : Screen s F B.R.G where
  toLectern := gLect r F
  tested := (gLect r F).tested_rank (RawAPI.same r)
  okLin _ _ _ _ := (fair_lin _).adm
  okBr _ _ _ _ _ _ ht := (paid_br _ ht).adm
  k := F
  residue := RingHom.id _
  onto _ _ _ h := RawAPI.onto r _ _ h
  lft _ _ U := U.tensor ⊤
  rgt _ _ U := .tensor ⊤ U
  ker_lft X Y Z A h := by
    change (r.map (X.pair Z) (Y.pair Z) (A.tensor (Mat.id Z.space))).ker = _
    rw [tensor_map r F X Y Z Z h ((gLect r F).ok_id _), (r.good F).id, Sb.tensor_top]
    exact ((tRight_exact _).sub_ker (r.map X Y A)).symm
  ker_rgt X Y Z A h := by
    change (r.map (X.pair Y) (X.pair Z) ((Mat.id X.space).tensor A)).ker = _
    rw [tensor_map r F X X Y Z ((gLect r F).ok_id _) h, (r.good F).id, Sb.top_tensor]
    exact ((tLeft_exact _).sub_ker (r.map Y Z A)).symm

open ArithmeticIntersections.Toric

variable {F} {a b t : ℝ}

omit [B.Valid] in
lemma jet_incl {K : LField} (h : F ≤ K) (p : F × F) :
    jet r a (pairMap (LField.incl h) p) t = jet r a p t := by
  unfold jet
  rw [← linM_map, r.full.incl h (fair_lin p).adm]

omit [B.Valid] in
lemma pkt_jet {P : Site} (h : P.Over F) :
    (axes r a).pkt P t = jet r a (xy F P) t := by
  rw [← incl_xy (site_over.mpr le_rfl) (site_over.mp h), jet_incl]
  rfl

lemma pkt_view {P : Site} (h : P.Over F) :
    (axes r a).pkt P t = (gView r F).jet a (xy F P) t :=
  pkt_jet r h

lemma rot_view {ζ : DyadRoot} (h : DyadRoot.Over ζ F) :
    (axes r a).rot ζ = (gView r F).mp (bin s a) (bin s a) (rotM s a (unitAt F ζ)) := by
  have hm : DyadRoot.Over ζ _ := root_over.mpr le_rfl
  rw [← incl_unitAt hm (root_over.mp h), ← rotM_map]
  exact (r.full.incl _ (paid_unit hm).adm).symm

variable (F)

omit [B.Valid] in
lemma head_eq :
    (axes r a).head t = r.map (F := F) (bin s a) (bin s a) (headM s a t) := by
  rw [← headM_map (LField.incl (bot_le : ⊥ ≤ F))]
  exact (r.full.incl _ paid_head.adm).symm

lemma br_view (q : ℕ) (ht : 0 ≤ t) :
    brackets r a b q t = (gView r F).brace a b q t := by
  unfold Screen.brace Screen.chop₂
  rw [← brM_map (LField.incl (bot_le : ⊥ ≤ F))]
  exact congrArg Mor.ker (r.full.incl _ (paid_br q ht).adm).symm

lemma rank_shelf (a : ℝ) : (shelf r a).rank = max a 0 :=
  (RawAPI.rank r (bin s a)).trans (line_rank ..)

variable {F}

lemma rank_jet {p : F × F} (hp : irr p = ⊤) :
    B.R.rank (jet r a p t).obj = min (max a 0) (max t 0) :=
  ((gView r F).len_jet a hp t).trans (one_mul _)

lemma rank_pkt (P : Site) :
    B.R.rank ((axes r a).pkt P t).obj = min (max a 0) (max t 0) :=
  rank_jet r (irr_xy (site_over.mpr le_rfl))

lemma mono_jet (p : F × F) : Monotone (jet r a p) :=
  (gView r F).mono_jet a p

lemma mono_pkt (P : Site) : Monotone ((axes r a).pkt P) :=
  mono_jet r (xy _ P)

lemma fill_pkt {ι : Type} [Fintype ι] (P : ι → Site) (d : ι → ℝ)
    (hp : Function.Injective P) (hd : ∀ i, 0 ≤ d i) (he : ∑ i, d i = a) :
    Finset.univ.sup (fun i => (axes r a).pkt (P i) (d i)) = ⊤ := by
  obtain ⟨K,hK⟩ : ∃ K, ∀ i, (P i).Over K :=
    (eventually_all.mpr fun i => site_event (P i)).exists
  refine Eq.trans ?_ ((gView r K).fill (fun i => xy K (P i)) d
    (fun i => irr_xy (hK i)) hd (fun i j h => sep_xy (hK i) (hK j) (hp.ne h)) he)
  exact Finset.sup_congr rfl fun i _ => pkt_view r (hK i)

omit [B.Valid] in
lemma head_idem :
    (axes r a).head t ≫ₐ (axes r a).head t = (axes r a).head t := by
  rw [head_eq r ⊥, ← (r.good ⊥).seq paid_head.adm paid_head.adm, headM_idem]

lemma head_both :
    ((axes r a).head t).range = (axes r a).pkt .origin t ∧
    ((axes r a).head t).ker = (axes r a).pkt .infinity (a - t) := by
  rw [pkt_view r (F := ⊥) Site.over_origin, pkt_view r (F := ⊥) Site.over_infinity]
  exact (gView r ⊥).head_spaces paid_head.adm

lemma rot_one : (axes r a).rot 1 = aid _ := by
  rw [rot_view r (F := ⊥) DyadRoot.over_one, unitAt_one, rotM_one, (gView r ⊥).id]
  rfl

lemma rot_mul (ζ η : DyadRoot) :
    (axes r a).rot (ζ * η) = (axes r a).rot ζ ≫ₐ (axes r a).rot η := by
  obtain ⟨K,h,k,l⟩ := ((root_event ζ).and
    ((root_event η).and (root_event (ζ * η)))).exists
  rw [rot_view r h, rot_view r k, rot_view r l, unit_mul h k l, ← rotM_mul]
  refine (gView r K).seq _ (bin s a) _ ?_ ?_
  · exact (paid_unit h).adm
  · exact (paid_unit k).adm

lemma rot_pkt_le (ζ) (P : Site) :
    ((axes r a).rot ζ).push ((axes r a).pkt P t) ≤ (axes r a).pkt (P.rotate ζ) t := by
  obtain ⟨K,h,k,l⟩ := ((root_event ζ).and
    ((site_event P).and (site_event (P.rotate ζ)))).exists
  rw [rot_view r h, pkt_view r k, pkt_view r l]
  exact (gView r K).rot_jet (fun _ => (paid_unit h).adm) (irr_xy k) (det_rotate h k l)

lemma rot_pkt (ζ) (P : Site) :
    ((axes r a).rot ζ).push ((axes r a).pkt P t) = (axes r a).pkt (P.rotate ζ) t := by
  apply le_antisymm (rot_pkt_le ..)
  have h := rot_pkt_le (a := a) (t := t) r ζ⁻¹ (P.rotate ζ)
  rw [← P.rotate_mul, inv_mul_cancel, P.rotate_one] at h
  refine (le_trans ?_ (((axes r a).rot ζ).push_mono h))
  rw [← Mor.seq_push, ← rot_mul, inv_mul_cancel, rot_one]
  simp

lemma rank_plane (r : Realization s B) (a b : ℝ) :
    (plane s a b).rank = max a 0 * max b 0 := by
  rw [← rank_shelf r, ← rank_shelf r]
  exact (RawAPI.rank r (pair s a b)).symm.trans (B.R.rank_tensor ..)

lemma rank_brackets (q : ℕ) (ht : 0 ≤ t) :
    B.R.rank (brackets r a b q t).obj =
    max a 0 * max b 0 - max (a - t) 0 * max (b - q * t) 0 := by
  rw [← rank_plane r, ← rank_plane r, br_view r ⊥ q ht]
  exact ((gView r ⊥).len_brace ht).trans (one_mul _)

lemma rectangle (a b : ℝ) (P : Site) {u e : ℝ}
    (ht : 0 ≤ t) (hu : 0 ≤ u) (he : t + u ≤ e) :
    ((axes r a).pkt P t).tensor ((axes r b).pkt P u) ≤ brackets r a b 1 e := by
  obtain ⟨K,h⟩ := (site_event P).exists
  rw [br_view r K _ ((add_nonneg ht hu).trans he), pkt_view r h, pkt_view r h]
  refine le_trans (le_inf (Sb.tensor_mono le_rfl le_top) (Sb.tensor_mono le_top le_rfl)) ?_
  exact (gView r K).rect_diag (irr_xy h) ht hu he

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
