module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Runs
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Mill
public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowAPI
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.Translate
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Eligible
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.GroundTop
import OAI.NumberTheory.Langlands.HeckeLFunctions.Panorama.Air.VisibleProof
import OAI.NumberTheory.Langlands.LWireBasic
import OAI.NumberTheory.Langlands.ArrowBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Bounds

/-! Generated families and their generic arrows. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Roof

open ArithmeticIntersections Arith FundamentalCurve Tower Filter _root_.Topology
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]
  (L : T.Level) {n : ℕ} (M : Mosaic T n) (C : Fan.Chart T n)
  {X Y : B.R.N}

/-- Generated, **without** the growth restriction. -/
abbrev Born (t : Pose L n → B.R.view.A X Y) : Prop :=
  L.denoms.Generated (.free _ n) t

/-- Level wires displayed on the generic unary view. -/
private abbrev dress : B.R.view.Dress L.arena B.k where
  scalar := L.wires.scalar
  score := L.wires.score
  rank_eq _ := rfl

structure Morning : Prop where
  valid : (L.horiz false).Valid false
  law : L.D.TranslateLaw false
  ext : L.D.comp (TimeGroup.map L.proj).toMonoidHom ≤ T.D
  scores : L.CoreScores
  denoms : L.denoms.Laws
  contact : L.ground.LambdaRules
  compact : L.CompactLaws

namespace Morning
variable {L} (s : Morning L)
include s

variable (g : Mor (L.wire X).gen (L.wire Y).gen)

theorem lid {p} (hp : (L.horiz false).cut p = (L.horiz false).F.genGraph g) :
    B.R.view.graph (L.liftArrow g) = p.val :=
  ((L.horiz false).realize.cut_genGraph g).symm.trans
    ((congrArg (L.horiz false).realize.cut hp.symm).trans (s.valid.realize_cut p))

theorem enters_lift : L.D.sub.mem (B.R.view.graph (L.liftArrow g)) := by
  obtain ⟨p,hp⟩ := s.valid.full ((L.horiz false).F.genGraph g)
  rw [s.lid g hp]; exact p.property

theorem enters {f : B.R.view.A X Y} (hf : L.wires.rat f) :
    T.D.sub.mem (B.R.view.graph f) := by
  obtain ⟨g,-,rfl⟩ := hf
  exact s.ext.1 (s.enters_lift g)

private theorem sees (i : Fin n) :
    (wide M C L).Sees (M.incl (T.enter i (B.R.view.graph (L.liftArrow g))))
      (fun x => B.R.view.graph (L.wires.tr (x i) (L.liftArrow g))) := by
  intro a
  have mem := s.enters_lift g
  change C.sub.incl (a.leg (M.out _)) = _
  erw [M.round, T.enter_of_mem i (s.ext.1 mem), a.sec]
  apply congrArg C.Q.cls
  funext m
  let z := a.z m i
  let w := TimeGroup.map L.proj z
  refine (T.D.eval_of_mem z (s.ext.1 mem)).symm.trans ((s.ext.2 z mem).symm.trans ?_)
  obtain ⟨p,hp⟩ := s.valid.full ((L.horiz false).F.genGraph g)
  rw [s.lid g hp]
  change L.D.eval w (L.D.sub.incl p) = B.R.view.graph (L.arrowTr w _)
  erw [L.D.eval_incl, Level.arrowTr, L.down_liftArrow]
  exact (s.lid _ ((s.law.lifts w p).symm.trans (by rw [hp]; exact (L.D.translate false w).cut_genGraph g))).symm

theorem unary (i : Fin n) : ∃ f,
    Runs M C L (fun x => L.wires.tr (x i) (L.liftArrow g)) f ∧
    M.graph f = T.enter i (B.R.view.graph (L.liftArrow g)) := by
  have k := s.sees M C g i
  obtain ⟨f,h⟩ := Panorama.Visible.of_graph k
  exact ⟨f,h,(congrArg (fun p => M.out p) (h.sees.eq k)).trans (M.round _)⟩

private theorem air : (wide M C L).Air (dress L) where
  escape s hs a :=
    UFrame.omega_le_atTop (eventually_all.mpr fun _ => eventually_all.mpr fun _ =>
      eventually_all.mpr fun ne => (separates M C L a).avoid hs ne)
  unary i _ hf := by
    obtain ⟨f,-,rfl⟩ := hf
    obtain ⟨_,k,-⟩ := s.unary M C f i
    exact ⟨_,k⟩

theorem run [T.ProductLaws] {t : Pose L n → B.R.view.A X Y} (ht : Born L t) :
    ∃ f, Runs M C L t f := by
  have : (dress L).W.Laws := s.scores.laws
  have : (show (dress L).W.Denoms from L.denoms).Laws := s.denoms
  have := M.attained
  exact (s.air M C).generated (c := Context.free _ n) ht

variable {t : Pose L n → B.R.view.A X Y}

set_option backward.isDefEq.respectTransparency.types false in
theorem compatibility (ht : Born L t) : L.wires.score.Covariant t := by
  have := s.scores
  have := s.contact
  have := s.denoms
  have := s.compact
  exact ht.covariant

theorem fixed (hn : 0 < n) (f : Mor X Y) :
    Born L (fun _ : Pose L n => B.R.view.i.map f) := by
  have := s.scores
  apply Wires.Denoms.Generated.clear hn
  exact (s.scores.clear_iff_integral _).mpr ⟨f,rfl⟩

theorem neg (ht : Born L t) : Born L (-t) := by
  refine (ht.seq (s.fixed ht.pos (-aid Y))).congr (fun _ => ?_)
  change t _ ≫ₐ B.R.view.i.map (-aid Y) = -t _
  rw [AF.map_neg, AF.map_aid, Mor.seq_neg, Mor.seq_aid]

end Morning

theorem move_born (b : Pose L n) {t : Pose L n → B.R.view.A X Y} (ht : Born L t) :
    Born L (fun x => t (b*x)) :=
  ht.substLabels (fun i => ⟨i,b i⟩)

end OAI.NumberTheory.Langlands.HeckeLFunctions.Roof
