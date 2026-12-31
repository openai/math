module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Removal
public import OAI.NumberTheory.Langlands.FundamentalCurve.WindowAxisUnary
public import OAI.NumberTheory.Langlands.FundamentalCurve.Laws
public import OAI.NumberTheory.Langlands.FundamentalCurve.SourceAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.JetFullAPI

import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProductBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.StageDiag
import OAI.NumberTheory.Langlands.FundamentalCurve.Arc.ArcBasic

/-! Mixed cuts in horizontal coordinates. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

class AJHorizontal : Prop where
  depTowerCompletionAPI : TowerCompletionAPI
  depProductLawsAPI : ProductLawsAPI
  depHaveAxisUnary : HaveAxisUnary
  depHaveDiagLength : HaveDiagLength
  depLevelSourceAPI : LevelSourceAPI
  depJetLevelAPI : JetLevelAPI

namespace AJHorizontal
attribute [instance] depTowerCompletionAPI
attribute [instance] depProductLawsAPI
attribute [instance] depHaveAxisUnary
attribute [instance] depHaveDiagLength
attribute [instance] depLevelSourceAPI
attribute [instance] depJetLevelAPI
end AJHorizontal

namespace Tower
open ArithmeticIntersections Arith
open scoped Ac

attribute [local implicit_reducible] NNReal.toReal

variable [AJHorizontal]
    {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K]
    {L : T.Level} (A : T.Atlas) [A.Valid]
    {X Y E : B.R.N} {w u : NNReal}
    {a b f g H : Profile L.K} {x : (T.prod Bool).pred X}

namespace Level

def widen (L : T.Level) : L.unary.Emb T.unary :=
  WireSys.Sub.inclusion (L.sub_le (M := .full) le_top)

def lane (L : T.Level) (i : Bool) : L.unary.Emb (T.prod Bool) :=
  (T.axis i).comp L.widen

omit [SecondCountableTopology T.K] in
lemma enter (i) (x : L.unary.pred X) :
    T.enter i (L.D.sub.incl x) = L.lane i x :=
  T.enter_incl i (L.widen x)

omit [SecondCountableTopology T.K] in
lemma lane_range :
    (L.lane false).range.mem x ↔ (T.const true).mem x ∧ (T.stages fun _ => L).mem x := by
  rw [WireSys.Emb.mem_range,T.mem_stages]
  constructor
  · rintro ⟨y,rfl⟩
    have h := T.axis_const (y := true) (j := false) (by decide) (L.widen y)
    refine ⟨h,?_⟩
    rintro (_|_)
    · exact (T.axis_stage _ _ (L.widen y)).mpr y.property
    · exact T.const_le_stage _ _ h
  · rintro ⟨c,s⟩
    let f : Unit ↪ Bool := ⟨fun _ => false, fun _ _ _ => rfl⟩
    obtain ⟨y,rfl⟩ := (T.reindex_iff f x).mpr (by
      rintro (_|_) h
      · exact (h ⟨(),rfl⟩).elim
      · exact c)
    obtain ⟨z,rfl⟩ := T.axis_surjective () y
    specialize s false
    rw [T.reindex_axis] at s ⊢
    exact ⟨⟨z.val,(T.axis_stage _ _ z).mp s⟩,rfl⟩

end Level

namespace Atlas

abbrev Stage (L : T.Level) : (T.prod Bool).Sub := T.stages fun _ => L

lemma pairLaws : A.DiagArcLaws true false := A.diagArcLaws (by decide : false ≠ true)

omit [AJHorizontal] [B.Valid] [B.R.NeutralTensor] [T.Valid] [SecondCountableTopology T.K] in
lemma fits_pull (hf : f.mass ≤ w) : (f.pull L.proj).mass ≤ w := by
  rwa [Profile.mass_pull _ _ L.proj_surjective]

lemma ready_pair (hf : f.mass ≤ w) :
    (A.arc true false).Ready (TimeGroup.kappa T.K) w (f.pull L.proj) :=
  A.pairLaws.ready (fits_pull hf)

lemma widen_jet (hf : f.mass ≤ w) (y : L.unary.pred X) :
    L.widen ((A.proj_isTape L).jet w f y) =
      A.isTape.jet w (f.pull L.proj) (L.widen y) := by
  have eq : Level.projOfLE (show L ≤ .full from le_top) = L.proj := by cases L <;> rfl
  have j := A.isTape.jetMap (show L ≤ .full from le_top)
  rw [eq] at j
  apply (Level.full (T := T)).D.sub.incl.injective
  change L.D.sub.incl _ = _
  rw [(A.proj_isTape L).onWires.incl_jet hf,A.isTape.onWires.incl_jet (fits_pull hf)]
  symm
  exact (j (A.proj_isTape L)).jet_eq hf ((L.mem_iff_core _).mp y.property)

lemma active (hf : f.mass ≤ w) (y : L.unary.pred X) :
    L.lane false ((A.proj_isTape L).jet w f y) =
      (A.arc true false).wCut w (f.pull L.proj) (L.lane true y) := by
  change T.axis false (L.widen _) = (A.arc _ _).wCut _ _ (T.axis true (L.widen y))
  rw [A.widen_jet hf, (A.axisUnary false).jet (fits_pull hf), A.pairLaws.axis (fits_pull hf)]

lemma lane_K (f : Profile L.K) (w : NNReal) :
    L.lane false ((A.proj_isTape L).kernel w f) =
      (A.arc true false).kernel w (f.pull L.proj) := by
  rw [A.pairLaws.kernel, ← (A.axisUnary false).kernel]
  refine congrArg (T.axis false).app (a₁ := L.widen ((A.proj_isTape L).kernel w f)) ?_
  have eq : Level.projOfLE (show L ≤ .full from le_top) = L.proj := by cases L <;> rfl
  have j := A.isTape.jetMap (show L ≤ .full from le_top)
  rw [eq] at j
  apply (Level.full (T := T)).D.sub.incl.injective
  change L.D.sub.incl _ = _
  rw [(A.proj_isTape L).onWires.incl_kernel,A.isTape.onWires.incl_kernel]
  exact ((j (A.proj_isTape L)).kernel ..).symm

def slot (L : T.Level) (w : NNReal) (f : Profile L.K) (x : (T.prod Bool).pred X) :=
  Classical.epsilon fun y => L.lane false y = (A.arc true false).wCut w (f.pull L.proj) x

def wallK (L : T.Level) (w) (f) (X) :=
  L.unary.ten.lcyl X ((A.proj_isTape L).kernel w f)

lemma lane_wall (f : Profile L.K) (w : NNReal) (X) :
    L.lane false (A.wallK L w f X) =
      (A.arc true false).den w (f.pull L.proj) X := by
  rw [wallK, WireSys.Emb.app_lcyl, A.lane_K]
  rfl

lemma lane_slot (hf : f.mass ≤ w) (hx : (Stage L).mem x) :
    L.lane false (A.slot L w f x) = (A.arc true false).wCut w (f.pull L.proj) x := by
  have ne : false ≠ true := by decide
  have h1 := A.pairLaws.wCut_stages (A.verticalLaws _) (T.diagLaws ne) ne hf hx
  have h2 := A.pairLaws.const (fits_pull hf) x
  exact Classical.epsilon_spec ((L.lane false).mem_range.mp (L.lane_range.mpr ⟨h2,h1⟩))

lemma lane_mixed (a) (hb : b.mass ≤ w) (hx : (Stage L).mem x) :
    L.lane false (A.mixed L w a b x) =
      (A.arc true false).gCut w (a.pull L.proj) (b.pull L.proj) x := by
  rw [← L.enter]
  let P := fun y => T.enter false (L.D.sub.incl y) =
    (A.arc true false).gCut w (a.pull L.proj) (b.pull L.proj) x
  suffices ∃ y, P y from Classical.epsilon_spec this
  unfold P
  refine ⟨A.slot L w b x ⊓ A.wallK L w a X, ?_⟩
  rw [L.enter,(L.lane false).app_inf,A.lane_slot hb hx,A.lane_wall]
  rfl

lemma mixed_eq (a) (hb : b.mass ≤ w) (hx : (Stage L).mem x) :
    A.mixed L w a b x = A.slot L w b x ⊓ A.wallK L w a X := by
  apply (L.lane false).injective
  rw [A.lane_mixed a hb hx,(L.lane false).app_inf,A.lane_slot hb hx,A.lane_wall]
  rfl

omit [AJHorizontal] [B.Valid] [B.R.NeutralTensor] [T.Valid] [SecondCountableTopology T.K] in
lemma early (h : a ≤ b) : Arc.Earlier (a.pull L.proj) (b.pull L.proj) :=
  ⟨fun _ => Profile.nonneg .., Profile.measurable _, fun _ => h _⟩

lemma restrict_slot (h : f ≤ g) (hg : g.mass ≤ w) (hx : (Stage L).mem x) :
    A.slot L w g x ⊔ A.wallK L w f X = A.slot L w f x := by
  have hf := (Profile.mass_le_mass h).trans hg
  apply (L.lane false).injective
  rw [(L.lane false).app_sup,A.lane_slot hg hx,A.lane_slot hf hx,A.lane_wall]
  exact (A.ready_pair hg).restrict (early h) (early le_rfl) _

lemma rk_wall (hf : f.mass ≤ w) (X) :
    rk (A.wallK L w f X) = A.tape.mult * (w - f.mass) * L.unary.mass X := by
  rw [← (L.lane false).rk_app, A.lane_wall, (A.ready_pair hf).rk_den,
    A.pairLaws.mult, ← Profile.mass_pull _ _ L.proj_surjective, (L.lane false).mass_eq]
  rfl

lemma rk_mixed (h : a ≤ b) (hb : b.mass ≤ w) (hx : (Stage L).mem x) :
    rk (A.mixed L w a b x) =
      A.tape.mult * (b.mass-a.mass) * rk x + A.tape.mult * (w - b.mass) * L.unary.mass X := by
  rw [← (L.lane false).rk_app,A.lane_mixed _ hb hx,(A.ready_pair hb).rk_gCut (early h),
    ← A.lane_wall,(L.lane false).rk_app,A.rk_wall hb,A.pairLaws.mult,
    MeasureTheory.integral_sub (Profile.integrable _) (Profile.integrable _),
    ← Profile.mass_pull b _ L.proj_surjective, ← Profile.mass_pull a _ L.proj_surjective]
  rfl

lemma wall_le (h : a ≤ b) (hb : b.mass ≤ w) (hx : (Stage L).mem x) :
    A.wallK L w b X ≤ A.mixed L w a b x := by
  rw [← (L.lane false).app_le_app,A.lane_wall,A.lane_mixed _ hb hx]
  exact (A.ready_pair hb).den_le_gCut (early h) x

lemma mixed_bot (h : a ≤ b) (hb : b.mass ≤ w) (X) :
    A.mixed L w a b ⊥ = A.wallK L w b X := by
  apply (L.lane false).injective
  rw [A.lane_wall,A.lane_mixed _ hb ((Stage L).toClosed.bot (X := X))]
  exact (A.ready_pair hb).gCut_bot (early h)

lemma mixed_le (ha : a ≤ f) (hb : b ≤ g) (hf : f ≤ g)
    (hg : g.mass ≤ w) (hx : (Stage L).mem x) :
    A.mixed L w f g x ≤ A.mixed L w a b x := by
  rw [← (L.lane false).app_le_app,A.lane_mixed _ hg hx,
    A.lane_mixed _ ((Profile.mass_le_mass hb).trans hg) hx]
  exact inf_le_inf ((A.ready_pair hg).wCut_le (early hb) _)
    ((A.ready_pair ((Profile.mass_le_mass hf).trans hg)).den_le (early ha) _)

end Atlas
end Tower
end OAI.NumberTheory.Langlands.FundamentalCurve
