module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reframe
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Breeze.Draft
public import OAI.NumberTheory.Langlands.AG.GD.Fresh
public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.AG.DimensionRelative
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Layout
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.LayoutGeo

/-!
# Geometry of reframing
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


variable {R : Roster} {S : Shape R}

class CourtyardAPI (k : Type) [Field k] : Prop where
  layout {X : Space k} {ι : Type} [Fintype ι] {f : X ⟶ AffSpace (pt k) ι} :
    OpenImm f → QP X ∧ Smooth (toPt X) ∧ PureDim X (Fintype.card ι)

variable [CourtyardAPI R.k]

namespace Shape

variable (S) (l : ℕ)

lemma table_geometry : QP (S.table l) ∧ Smooth (toPt (S.table l)) ∧
    PureDim (S.table l) (Fintype.card (S.Full l)) :=
  CourtyardAPI.layout (S.glyph_open l)

lemma castle_geometry : QP (S.castle l) ∧ Smooth (toPt (S.castle l)) ∧
    PureDim (S.castle l) (Fintype.card (S.Full l)) :=
  CourtyardAPI.layout (S.paw_open l)

lemma atlas_pqp : PerfectQP (S.atlas l) :=
  .of_iso (asIso (S.script l)) ((S.table_geometry l).1.perfection _)

lemma permit_pqp : PerfectQP (S.permit l) :=
  .of_iso (asIso (S.wax l)) ((S.castle_geometry l).1.perfection _)

lemma tent_pqp (ι : Type) [Finite ι] : PerfectQP ((AffSpace (pt R.k) ι).perfection R.p) := by
  let := Fintype.ofFinite ι
  exact (CourtyardAPI.layout (OpenImm.of_isIso (𝟙 _))).1.perfection _

end Shape

omit [CourtyardAPI R.k] in
lemma open_plot_base {k : Type} [CommRing k] {X Y U V T : Space k}
    {a : V ⟶ U} {b : V ⟶ Y} {s : U ⟶ X} {t : Y ⟶ X} {r : U ⟶ T}
    (sq : IsPullback a b s t) (h : OpenImm (prod.lift s r)) :
    OpenImm (prod.lift b (a ≫ r)) := by
  apply h.base (a := a) (c := prod.map t (𝟙 _))
  refine IsPullback.of_bot (v₂₁ := prod.fst) (v₂₂ := prod.fst) (h₃₁ := t) sq ?_ ?_
  · exact prod.hom_ext sq.w rfl
  · refine Space.isPullback_of_app rfl ?_ ?_
    · intro A _ _ he h'
      have e := congrArg Prod.snd he
      exact Prod.ext h' e
    · intro A z y he
      exact ⟨(y,z.2), Prod.ext he.symm rfl, rfl⟩

namespace Reframe

variable {X : Space R.k} (l : ℕ) (q : X ⟶ S.inputs)

omit [CourtyardAPI R.k] in
lemma src_base_breeze {Y V : Space R.k} {a : V ⟶ arrows l q} {b : V ⟶ Y} {f : Y ⟶ X}
    (sq : IsPullback a b (src l q) f) : Breeze b :=
  (Breeze.of_openImm (open_plot_base sq (plot_open l q))).comp (.perfect_affine ..)

variable [ChartedAPI R.k]

lemma src_pqpRep : PQPRep (src l q) :=
  fun _ _ _ _ _ sq hy =>
    (hy.prod (Shape.tent_pqp _)).openImm (open_plot_base sq (plot_open l q))

variable {q}

lemma fresh {l : ℕ} (P : Reframe l q) : P.gd.Fresh where
  base sq hy :=
    ⟨(hy.prod (Shape.tent_pqp _).charted).openImm (open_plot_base sq (plot_open l q)),
     (src_base_breeze l q sq).isOpenMap⟩
  fiber sq _ := (src_base_breeze l q sq).fiber

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reframe
