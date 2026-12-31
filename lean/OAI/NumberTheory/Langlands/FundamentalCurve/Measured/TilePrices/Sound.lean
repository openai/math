module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Measured.TilePrices.Eval

/-!
# Soundness of expressions

Evaluation respects the null rules. Thus we can begin reading on sections:
the local evaluation prescription is unambiguous and can be glued.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Measured

open CategoryTheory

variable {k : Type} [Field k] {R B C : CommAlgCat.{0} k} {P : Patch R} {A : Atlas R P}
  {s t u : P.Tile}

open Forms Sites Filter Topology
open scoped TensorProduct

namespace TilePrices

variable [Points k] [Uncountable k] [Points.HeightAPI k] [RatPSD.StepAction]
  (T : TilePrices A) {d : Deco B} {f : B ⟶ A.F s}
  {c : Deco C} {g : C ⟶ A.F t} {i : B ⟶ C}

omit [Points k] [Uncountable k] [Points.HeightAPI k] [RatPSD.StepAction] in
private lemma free_lift {D : CommAlgCat.{0} k} {j : B ⟶ D} (hj : PositiveFree j.op)
    (hc : FppfClosed C) (i : B ⟶ C) : ∃ l, j ≫ l = i := by
  have h := IsPullback.of_hasPullback i.op j.op
  obtain ⟨l,e⟩ := (hj.baseChange h).section_of_fppfClosed hc
  exact ⟨(l ≫ Limits.pullback.snd _ _).unop, Quiver.Hom.op_inj (by
    rw [op_comp,Quiver.Hom.op_unop,Category.assoc,← h.w,← Category.assoc,e,Category.id_comp])⟩

/-- Nullity is sound, even if we map to a different decoration on a new test. -/
lemma sound {x} (hx : Null d x) (hi : d.Hom c i) (hg : Wide c g) :
    T.eval hg (Expr.map hi x) = 0 := by
  induction hx generalizing C t with
  | zero => simp
  | add _ _ ix iy => rw [map_add,map_add,ix hi hg,iy hi hg,add_zero]
  | smul _ _ ix => rw [Expr.map_reals_smul,eval_smul,ix hi hg,map_zero]
  | @free B D d j x hj _ _ ix =>
    obtain ⟨l,rfl⟩ := free_lift hj hg.closed i
    rw [Expr.map_comp (d.hom_push j) hi.of_comp]
    exact ix _ _
  | @approx B d b N x hb p _ ih =>
    refine tendsto_nhds_unique tendsto_const_nhds (pages hg (hb.map hi) tendsto_tol (fun n => (p n).map hi) _ ?_)
    intro n j s h l sq
    rw [T.res_eval hg h (c.hom_push _) ((hg.res h).away sq) sq]

    change T.eval _ ((Expr.map hi x).restrict (i ((p n).x j))) = T.eval _ (Expr.map _ _)
    rw [Expr.restrict_map,← sub_eq_zero]
    have hv := ih n j (hi.away ((p n).x j)) ((hg.res h).away sq)
    rw [map_sub,map_sub] at hv
    exact hv

variable [HaveOmega k]

lemma eval_eq (hf : Wide d f) {x y : Expr d} (h : Expr.realize x = Expr.realize y) :
    T.eval hf x = T.eval hf y := by
  rw [← sub_eq_zero,← map_sub,← Expr.map_id (x-y)]
  exact T.sound ((Expr.realize_eq_zero _).mp (by rw [map_sub,h,sub_self])) _ _

/-- The constraint for a section value. -/
def Value (f : B ⟶ A.F s) (x : d.O) (v : T.H s) : Prop :=
  ∀ {t} (h : t ≤ s) {C : CommAlgCat.{0} k} {c : Deco C} {i} (hi : d.Hom c i)
    {g : C ⟶ A.F t} (hg : Wide c g), i ≫ g = f ≫ A.res h →
    ∀ e, Expr.realize e = hi.omap x → T.res h v = T.eval hg e

variable {T} {x : d.O} {v : T.H s}

omit [HaveOmega k] in
lemma Value.res (hv : T.Value f x v) (h : t ≤ s) (hi : d.Hom c i)
    (sq : i ≫ g = f ≫ A.res h) :
    T.Value g (hi.omap x) (T.res h v) := by
  intro _ a _ _ _ hj _ hl e y hy
  rw [res_res]
  exact hv (a.trans h) (hi.comp hj) hl (by
    rw [Category.assoc,e,← Category.assoc,sq,Category.assoc,A.comp]) _ (by
      rw [hy,hi.omap_comp])

omit [HaveOmega k] in
lemma value_glue {l r} (d : Split s l r)
    (hl : T.Value (f ≫ A.res d.left) x (T.res d.left v))
    (hr : T.Value (f ≫ A.res d.right) x (T.res d.right v)) :
    T.Value f x v := by
  intro t h C c i hi g hg sq y hy

  have aux u (m : u ≤ s) (hv : T.Value (f ≫ A.res m) x (T.res m v)) :
      T.res (show t ⊓ u ≤ t from inf_le_left) (T.res h v) =
      T.res inf_le_left (T.eval hg y) := by
    rw [res_eval_self,res_res,← T.res_res m inf_le_right]
    exact hv _ hi _ (by rw [← Category.assoc,sq,Category.assoc,Category.assoc,A.comp,A.comp]) y hy
  exact T.res_ext (d.sub h) (aux _ _ hl) (aux _ _ hr)

omit [HaveOmega k] in
lemma Value.eq (hv : T.Value f x v) (hf : Wide d f) {e} (he : Expr.realize e = x) :
    v = T.eval hf e := by
  simpa using hv le_rfl d.hom_id hf (by rw [A.id]; rfl) _ (by rwa [Deco.omap_id])

variable (T)

/-- A representative on a single open hitting the tile gives a solution.
We check against all constraints by passing to a further localization. -/
lemma one_piece (hf : Wide d f) {a} (hu : IsUnit (f a))
    {y} (hy : Expr.realize y = d.ores a x) : ∃ v, T.Value f x v := by
  obtain ⟨p,ep⟩ := (principal_toAway B a).exists_lift _ hu
  refine ⟨T.eval (hf.away ep) y, ?_⟩
  intro t h C c i hi g hg sq z hz
  have hu' : IsUnit ((i ≫ g) a) := by
    rw [sq]
    exact hu.map (A.res h).hom
  obtain ⟨l,el⟩ := (principal_toAway C (i a)).exists_lift g hu'

  have e : awayMap i a ≫ l = p ≫ A.res h := by
    rw [← cancel_epi (toAway B a),toAway_awayMap_assoc,el,sq,← Category.assoc _ p,ep]
  rw [T.res_eval _ _ (hi.away a) (hg.away el) e,
    T.map_eval hg (c.hom_push _) (hg.away el) el]
  apply T.eval_eq
  rw [← Deco.Hom.omap_realize,hy,← Deco.Hom.omap_realize,hz,← hi.ores_omap]
  rfl

lemma exists_value (hf : Wide d f) (x : d.O) : ∃ v, T.Value f x v := by
  rw [← Category.comp_id f,← A.id]
  apply hf.tile_locally (omega_locally x) (fun t h => ∃ v, T.Value (f ≫ A.res h) x v)
  · refine ⟨0, ?_⟩
    intro t h
    obtain rfl := le_bot_iff.mp h
    intros
    exact Subsingleton.elim ..
  · rintro t l r h d ⟨v,hv⟩ ⟨w,hw⟩
    obtain ⟨z,rfl,rfl⟩ := T.glue d v w
    exact ⟨z,value_glue d (by rwa [Category.assoc,A.comp]) (by rwa [Category.assoc,A.comp])⟩
  · rintro t h a g _ sq ⟨y,e⟩
    have hu : IsUnit ((f ≫ A.res h) a) := sq ▸ (toAway_unit B a).map g.hom
    exact T.one_piece (hf.res h) hu e

omit [HaveOmega k] [RatPSD.StepAction] in
lemma eq_locally (hf : Wide d f)
    {L : ∀ ⦃Y⦄, (Y ⟶ d.test) → Prop} (hL : Locally d.test L)
    {v w : T.H s}
    (loc : ∀ t (h : t ≤ s) (a : B) (g : away B a ⟶ A.F t)
      (_ : Wide (d.push (toAway B a)) g), toAway B a ≫ g = f ≫ A.res h →
      L (d.hom_push (toAway B a)).arrow → T.res h v = T.res h w) : v = w := by
  rw [← T.res_id v,← T.res_id w]
  refine hf.tile_locally hL (fun t h => T.res h v = T.res h w) (Subsingleton.elim ..) ?_ loc
  intro t l r h d hl hr
  exact T.res_ext d (by simp only [res_res,hl]) (by simp only [res_res,hr])

variable {T}

lemma Value.unique (hv : T.Value f x v) (hf : Wide d f)
    {w} (hw : T.Value f x w) : v = w := by
  apply T.eq_locally hf (omega_locally x)
  rintro t h a g hg sq ⟨y,e⟩
  exact (hv h (d.hom_push _) hg sq y e).trans (hw h (d.hom_push _) hg sq y e).symm

end TilePrices
end OAI.NumberTheory.Langlands.FundamentalCurve.Measured
