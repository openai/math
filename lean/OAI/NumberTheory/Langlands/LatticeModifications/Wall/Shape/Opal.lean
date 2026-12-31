module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Glint
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Key
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Cable
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Cirrus
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Nominal
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rainfall

/-!
Mass from a single interleaving grid.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape

open Langlands

variable {R : Roster} {S : Shape R} {l m n : ℕ} [NeZero l] [NeZero n]
variable (h : S.Fits m n) (g : (l : ℕ∞) ≤ m)
variable {X Y U V : Space R.k} {f : X ⟶ S.atlas l}

omit [NeZero l] [NeZero n] in
lemma opal_arrow [S.Tidy] (u v : X ⟶ S.atlas n)
    (e : u ≫ S.bridge h = v ≫ S.bridge h) :
    ∃ a : X ⟶ (S.gd l).arr,
      a ≫ (S.gd l).src = u ≫ S.forget (g.trans h.le) ∧
      a ≫ (S.gd l).tgt = v ≫ S.forget (g.trans h.le) := by
  rw [show S.forget (g.trans h.le) = S.forget h.le ≫ S.forget g from
    Space.hom_ext (fun _ x => (forget_forget x ..).symm)]
  let b : X ⟶ (S.curb h).arr := {
    app := fun x => ⟨u.app x, v.app x, (S.street m).id.app ((S.bridge h).app (u.app x)), by simp, by
      simp; rw [← comp_app,e]; rfl⟩
    naturality := by intros; simp only [Space.Hom.naturality]; rfl
  }
  let F := (S.key h).trans (S.forgetMap g)
  refine ⟨b ≫ F.arr, ?_, ?_⟩

  · exact Space.hom_ext (fun _ x => F.src (b.app x))
  · exact Space.hom_ext (fun _ x => F.tgt (b.app x))

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
    [ChartChow R.k]

abbrev pensionTask (a : U ⟶ S.atlas n) (P : ECy U (S.overhead n) →ₗ[ℚ] ℝ) : Prop :=
  Pension (S.trimProbe m (R.jetDimens m)) (S.bridgeOp h) a P

open Classical in
def gratuity (a : U ⟶ S.atlas n) : ECy U (S.overhead n) →ₗ[ℚ] ℝ :=
  if e : ∃ P, pensionTask h a P then e.choose else 0

def opal : Cup.Degree (S.gd l) (S.overhead l) where
  mass f :=
    gratuity h (pb.fst (S.forget (g.trans h.le)) f) ∘ₗ
      ECy.cap ((S.forgetOp _).base (pb.isPullback ..)) _

variable [ChartDimAPI R.k] [ECyAPI R.k] [CycleAPI R.k] [ChartNormalization R.k]
variable [S.River] [S.Tidy] [S.Hall]

lemma task_unique (hx : Cup.Thin (S.gd l) (S.overhead l) f)
    {a : U ⟶ S.atlas n} {u : U ⟶ X}
    (s : IsPullback a u (S.forget (g.trans h.le)) f) :
    ∃! P, pensionTask h a P := by
  have hu := course_thin (River.forget _) (S.forgetMap _) s hx
  have ht := hall_PQP (S:=S) m
  obtain ⟨Z,p,q,cz,cp,s'⟩ := (River.bridge h).descends ht.charted hu.charted hu.closed
    (saturated_of_ride (by
      intro W j v e
      obtain ⟨b,eb,tb⟩ := opal_arrow h g (j ≫ a) v ((Category.assoc ..).trans e)
      rw [s.range_ptMap]
      rintro _ ⟨w,rfl⟩
      change ptMap _ (ptMap v w) ∈ Set.range (ptMap f)
      rw [← ptMap_comp, ← tb, ptMap_comp, ← hx.stable, ← ptMap_comp, eb, Category.assoc, s.w]
      exact ⟨ptMap (j ≫ u) w, by rw [← ptMap_comp, Category.assoc]⟩))
  exact Pension.existsUnique (River.bridge h) _ ht s' cz
    (((River.bridge h).dim_aboard s' cz).mp hu.dim) cp

lemma gratuity_ok (hx : Cup.Thin (S.gd l) (S.overhead l) f)
    {a : U ⟶ S.atlas n} {u : U ⟶ X}
    (s : IsPullback a u (S.forget (g.trans h.le)) f) :
    pensionTask h a (gratuity h a) := by
  have e := (task_unique h g hx s).exists
  rw [gratuity, dite_eq_left e]; exact e.choose_spec

lemma opal_pushAt
    (hx : Cup.Thin (S.gd l) (S.overhead l) f)
    {f' : Y ⟶ S.atlas l} (hy : Cup.Thin (S.gd l) (S.overhead l) f')
    {i : Y ⟶ X} (hi : PQPProper i) (e : i ≫ f = f')
    {a : V ⟶ S.atlas n} {u : V ⟶ Y}
    (s : IsPullback a u (S.forget (g.trans h.le)) f') (z) :
    (opal h g).mass f (ECy.push i z) =
      gratuity h a (ECy.cap ((S.forgetOp _).base s) _ z) := by
  let t := pb.isPullback (S.forget (g.trans h.le)) f
  obtain ⟨j,ej,hj,w⟩ := (River.forget _).cable hx.charted hx.dim t hy.charted hy.dim s hi e
  have val := (task_unique h g hy s).unique
    (Pension.sub (gratuity_ok h g hx t) j ej hj) (gratuity_ok h g hy s)
  rw [← val, LinearMap.comp_apply, ← w]; rfl

lemma opal_push (hx : Cup.Thin (S.gd l) (S.overhead l) f)
    {i : Y ⟶ X} (ci : ClosedImm i)
    (hy : Cup.Thin (S.gd l) (S.overhead l) (i ≫ f)) (z) :
    (opal h g).mass f (ECy.push i z) = (opal h g).mass (i ≫ f) z :=
  opal_pushAt h g hx hy (.of_closedImm hy.charted hx.charted ci) rfl (pb.isPullback ..) z

lemma opal_at (hx : Cup.Thin (S.gd l) (S.overhead l) f)
    {a : U ⟶ S.atlas n} {u : U ⟶ X}
    (s : IsPullback a u (S.forget (g.trans h.le)) f) (z) :
    (opal h g).mass f z = gratuity h a (ECy.cap ((S.forgetOp _).base s) _ z) := by
  simpa only [ECy.push_id] using opal_pushAt h g hx hx (.of_isIso (𝟙 _)) (Category.id_comp _) s z

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
