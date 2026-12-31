module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Touchstone
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Backdrop.Ready
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.LiftNear
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ReadsTransfer
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Amplify

/-! # Dynamic stitching -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AlgebraicGeometry.Langlands Langlands
open Langlands.AG Space Wall _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
    {Y : Deck O σ} {D : Setting R} {r : Reading D O}
    {F : FieldOver R.toGround} {C : Scene S F}
    {s : Y.special.gd.Pixel} {Z : Set (Y.space F.ring)} {P : Y.Spar}
    {d : ℕ} {H : Hasse s d} {B : Set (Face H)} {N : Cone d}
    {ct : Y.Activation r C}
    {X : Type} [MulAction R.JAll X] {W : World C σ X}
    {ℓ : D.Stone} {m : ℝ} {u : X → ℝ}
    {I : Type} {U : UFrame I} (T : TwoStage F U)

open Langlands.UFrame Filter
open scoped Ultra
open MulOpposite _root_.Topology

variable {i : Fin d}

open Shape Scene

variable {Q : Osc F}

lemma full_raw (v : C.MerTune Q) :
    S.full v.raw = Matrices.map Witt.WB.witt v.data :=
  (S.fullAtlasEquiv Q.bar).apply_symm_apply _

lemma raw_pod (v : C.MerTune Q) (j : ℕ∞) :
    (S.forget le_top).app v.raw = S.pod j v.data := by
  apply (S.castJet _ _).injective
  rw [castJet_pod]
  change S.snapshot _ = _
  rw [snapshot_full,full_raw]
  rfl

lemma pilot_pod (f : C.Tune F.osc) (j : ℕ∞) :
    (S.atlas _).map F.osc.intoPool ((S.forget le_top).app f.toFramed.pilot.data) =
      S.pod j f.mer.data := by
  rw [intoPool_full,Framed.pilot_full]
  rfl


variable {c : Alto B i} {δ} (x : Touch ct c δ)
    {V : Finset c.K.Places} (sub : c.L ⊆ V)
    {J : Fount F} (Γ : CFF.Frame F.K V J.A)

variable (c J) in
/-- Chart evaluation of regular functions on the background. -/
abbrev Alto.color : c.K.Reg c.L ⟶ J.Q.pool :=
  CommAlgCat.ofHom (F.evalReg c.K Γ sub)

variable (c) in
abbrev Alto.paper : S.atlas O.level c.a.A :=
  O.base.app (Y.map.app c.a.x)


variable (c) in
lemma Alto.map_paper {A : R.Alg} (g : c.a.A ⟶ A) :
    (S.atlas _).map g c.paper = O.base.app (Y.map.app (c.a.point g)) := by
  rw [paper,← O.base.naturality,← Y.map.naturality]; rfl

lemma paper_base :
    (S.atlas _).map c.g c.paper =
      (S.forget le_top).app c.b.main.badge.data := by
  rw [Alto.map_paper,c.renders,Y.cart.w_app]
  exact c.b.main.low.symm

lemma paper_lift :
    (S.atlas _).map x.lift c.paper =
      (S.forget le_top).app x.f.toFramed.pilot.data := by
  rw [Alto.map_paper,x.render]
  exact (ct.arrived ..).layer.data


lemma paper_color {v} (h : c.b.backdrop.Reading Γ sub v) :
    (S.atlas _).map (c.g ≫ c.color sub J Γ) c.paper = S.pod O.level v.data := by
  rw [(S.atlas _).map_comp,paper_base,← (S.forget _).naturality,←raw_pod]
  refine congrArg _ (S.full_bijective.1 ?_)
  rw [full_raw,MerTune.Reads.data h,Score.data_map,full_map]
  rfl

lemma objective_color {v} (h : c.b.backdrop.Reading Γ sub v)
    (ctr : c.color sub J Γ ≫ (F.eval J.z).bar = x.loc ≫ F.osc.intoPool) :
    v.map (F.eval J.z) = (objective c.b.main.badge x.loc).mer := by
  apply MerTune.Reads.unique _ (Shape.Score.reads_tune _)
  rw [Badge.score_map,←Score.map_comp]
  convert MerTune.Reads.map h _ using 1
  rw [←Score.map_comp]
  exact congrArg (Score.map · _) (RingHom.ext fun a => ConcreteCategory.congr_hom ctr.symm a)


lemma dynamic [ReadingAPI] [JetLiftAPI] {e} (he : 2*e ≤ δ)
    (ctr : c.color sub J Γ ≫ (F.eval J.z).bar = x.loc ≫ F.osc.intoPool)
    (ready : c.b.backdrop.Ready Γ sub e)
    (y : c.a.A ⟶ J.Q.pool)
    (lift : y ≫ (F.eval J.z).bar = x.lift ≫ F.osc.intoPool)
    (close : ∀ k,
      J.Q.pn (y (S.pixel k c.paper) - c.color sub J Γ (c.g (S.pixel k c.paper))) ≤
        Real.exp (-(3 * (R.p : ℝ)^O.level * e))) :
    ∃ a : C.Path J.A, a.Follows c.b.backdrop Γ sub e ∧
      (S.atlas _).map y c.paper = (S.forget le_top).app a.tune.raw ∧
      a.evalTune J.z = x.f.mer := by
  obtain ⟨v,h,-⟩ := ReadingAPI.path c.b.backdrop Γ sub
  let u := (S.atlas _).map y c.paper
  have jet : Matrices.JetAgrees J.Q (S.castJet J.Q O.level u) (v.tune.jet O.level) (2*e) := by
    have ep := ready.pos
    have pp : 0 < (R.p : ℝ) := Nat.cast_pos.mpr (Nat.Prime.pos Fact.out)
    rw [show 2*e = 3 * R.p^O.level * e / R.p^O.level - e by field_simp; ring]
    apply jetAgrees_of_pixel ep.le (by positivity)
    · obtain ⟨_,_,_,m,k,l⟩ := ready
      exact (l h).data.mono (by nlinarith [(l h).nonneg,m.pos])
    intro i
    rw [←paper_color sub Γ h]
    unfold u
    rw [pixel_map,pixel_map]
    exact close i
  have agree : x.f.mer.Agrees (v.tune.map (F.eval J.z)) (2*e) := by
    rw [objective_color x sub Γ h ctr]
    exact x.agrees.mono he
  obtain ⟨a,path,eq,at_z⟩ := ready.lift h jet agree (by
    rw [←castJet_map]
    unfold u
    rw [←(S.atlas _).map_comp,
      show (F.eval J.z).poolMap = (F.eval J.z).bar from rfl,
      lift,(S.atlas _).map_comp,paper_lift,pilot_pod,castJet_pod]; rfl)
  refine ⟨a,path,?_,at_z⟩
  rw [raw_pod]
  exact (S.pod_eq_iff.mpr eq).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
