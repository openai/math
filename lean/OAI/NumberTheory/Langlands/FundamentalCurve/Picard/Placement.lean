module

public import OAI.NumberTheory.Langlands.TensorPP.InsertPP
public import OAI.NumberTheory.Langlands.ShapeBatch
public import OAI.NumberTheory.Langlands.WireSys.Attained
public import OAI.NumberTheory.Langlands.WireLabel
public import OAI.NumberTheory.Langlands.MeterTensor
import OAI.NumberTheory.Langlands.PP.CutsBasic

/-! Rank cylinder placements for the wreath argument. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Picard
open scoped Ac
variable {C : Ac} [Tensor C] (S : WireSys C)
  {α : Type*} (L : α → C) {X Y Z W : Ctx α}

lemma mass_ctx (h : ∀ a, S.mass (L a) = 1) (X : Ctx α) :
    S.mass (X.eval L) = 1 := by
  induction X using Ctx.induction with
  | one => exact S.mass_unit
  | leaf a => exact h a
  | pair X Y x y => exact (S.mass_tensor ..).trans (by rw [x,y,mul_one])

/-- Enough fresh positions for one coordinate per element. -/
lemma fresh (A : Type*) [Finite A] (a : α) :
    ∃ X, ∃ e : A → (Ctx.leaf a).Emb X, Pairwise (fun i j => (e i).Disjoint (e j)) := by
  let := Fintype.ofFinite A
  let X : Ctx α := ⟨Shape.chain (Fintype.card A),fun _ => a⟩
  let f : A ≃ X.pos := Fintype.equivOfCardEq (Shape.card_pos_chain _).symm
  refine ⟨X,fun i => .leaf X (f i), ?_⟩
  exact fun _ _ h _ _ e => h (f.injective e)

/-- Placement of any sublist job. -/
def put (e : X.Emb Y) : RankHom (S.pred (X.eval L)) (S.pred (Y.eval L)) :=
  (S.rankIso (e.split.iso.coh L)).comp (S.rankCyl (e.split.rest.eval L))

variable (e : X.Emb Y) (p : S.pred (X.eval L))

lemma put_eq : put S L e p = S.ten.insert e L p := by
  rw [S.ten.insert_eq e.split]
  rfl

lemma emb_put {T : WireSys C} (f : S.Emb T) :
    f (put S L e p) = put T L e (f p) := by
  rw [put_eq, put_eq]
  exact f.compat.insert ..

lemma put_trans (d : Y.Emb Z) :
    put S L (e.trans d) p = put S L d (put S L e p) := by
  simp only [put_eq, S.ten.insert_trans]

lemma put_inl (Y : Ctx α) :
    put S L (.inl X Y) p = S.ten.cyl (Y.eval L) p :=
  (put_eq ..).trans (S.ten.insert_inl ..)
lemma put_inr (Y : Ctx α) :
    put S L (.inr Y X) p = S.ten.lcyl (Y.eval L) p :=
  (put_eq ..).trans (S.ten.insert_inr ..)

/-- A placement into the left position of a larger job. -/
lemma put_left {d : (X.pair Z).Emb W} {e : X.Emb W}
    (h : (Ctx.Emb.inl X Z).trans d = e) :
    put S L d (S.ten.cyl (Z.eval L) p) = put S L e p := by
  rw [← h, put_trans, put_inl]

lemma put_right {d : (Z.pair X).Emb W} {e : X.Emb W}
    (h : (Ctx.Emb.inr Z X).trans d = e) :
    put S L d (S.ten.lcyl (Z.eval L) p) = put S L e p := by
  rw [← h, put_trans, put_inr]

lemma put_pair_left (d : Z.Emb W) :
    put S L (e.pair d) (S.ten.cyl (Z.eval L) p) = S.ten.cyl (W.eval L) (put S L e p) := by
  rw [← put_inl S L _ W, ← put_trans]
  apply put_left
  rfl

lemma put_pair_right (d : Z.Emb W) :
    put S L (d.pair e) (S.ten.lcyl (Z.eval L) p) = S.ten.lcyl (W.eval L) (put S L e p) := by
  rw [← put_inr S L _ W, ← put_trans]
  apply put_right
  rfl

/-- Outputs placed in disjoint slots commute. -/
lemma put_commute [S.Independent]
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (d : Z.Emb Y) (h : e.Disjoint d)
    (u : S.Label (X.eval L) A) (v : S.Label (Z.eval L) B) :
    (u.push (put S L e)).Commute (v.push (put S L d)) := by
  let P := S.pair (X.eval L) (Z.eval L)
  let j := put S L (e.join d h)
  have l : (u.onLeft P).push j = u.push (put S L e) := by
    refine Meter.ext fun s _ => put_left S L _ ?_
    rfl
  have r : (v.onRight P).push j = v.push (put S L d) := by
    refine Meter.ext fun s _ => put_right S L _ ?_
    rfl
  rw [← l, ← r]
  exact (u.commute_onLeft_onRight v P).push j

variable (hL : ∀ a, S.mass (L a) = 1) {D : S.Sub} (hd : D.AttainClosed)
include hL hd

lemma unput (h : D.mem (put S L e p)) : D.mem p := by
  rw [put_eq,S.ten.insert_eq e.split] at h
  apply hd
  apply WireSys.Sub.approx_of_cyl (show 0 < S.mass (e.split.rest.eval L) by rw [mass_ctx S L hL]; simp)
  simpa using D.map (e.split.iso.coh L).inv h

/-- Extraction when tag slice determines which of several coordinate slots holds `p`. -/
lemma unput_tag [S.Independent] {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Finite A] (m : S.Label (Z.eval L) A) (spots : A → X.Emb Y)
    (h : ∀ a, D.mem (S.ten.rect (m.cell {a}) (put S L (spots a) p))) :
    D.mem p := by
  classical
  let := Fintype.ofFinite A
  let P := S.pair (Z.eval L) (X.eval L)
  have k (a) : D.mem (P.rect (m.cell {a}) p) := by
    apply unput S L ((Ctx.Emb.refl Z).pair (spots a)) _ hL hd
    change D.mem (put S L ((Ctx.Emb.refl Z).pair (spots a))
      (S.ten.cyl (X.eval L) (m.cell {a}) ⊓ S.ten.lcyl (Z.eval L) p))
    rw [map_inf,put_pair_left,put_pair_right]
    have : put S L (.refl Z) (m.cell {a}) = m.cell {a} :=
      (put_eq ..).trans (S.ten.insert_refl ..)
    rw [this]
    exact h a
  have many (s : Finset A) : D.mem (P.rect (m.cell s) p) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.coe_empty,m.cell_empty,P.bot_rect]
      exact D.bot
    | @insert a s _ ih =>
      rw [Finset.coe_insert,Set.insert_eq,
        m.cell_union (measurableSet_singleton a) s.measurableSet,P.sup_rect]
      exact D.sup (k _) ih
  specialize many Finset.univ
  rw [Finset.coe_univ,m.cell_univ,P.top_rect] at many
  apply unput S L (.inr Z X) _ hL hd
  rw [put_inr]
  exact many

end OAI.NumberTheory.Langlands.FundamentalCurve.Picard
