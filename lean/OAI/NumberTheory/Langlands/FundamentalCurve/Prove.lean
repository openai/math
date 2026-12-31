module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.LiftSetupRules
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.CurveRules
import OAI.NumberTheory.Langlands.OrdersTransport
import OAI.NumberTheory.Langlands.FundamentalCurve.ProveRules

/-! # Verification of setup rules -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve
open CategoryTheory Sites Context Forms HeckeLFunctions

variable {k : Type} [Field k]
variable {D E : Display k}

/-- Approvals transfer along maps respecting markings. -/
lemma approval {m : Markings D} {n : Markings E}
    {F : DisplayMap D E} (h : ∀ i, (n i).restrict F = m i) (X) :
    n.approvals.approved (F.obj X) ⊆ m.approvals.approved X := by
  rintro _ ⟨r,rfl⟩
  refine ⟨{
    val := fun Y => r.val (F.obj Y)
    natural := fun f => by rw [← F.base_map]; exact r.natural _
    compatible := fun Y i => by rw [← h]; exact r.compatible _ _ }, rfl⟩

variable {G : Ground}

lemma denom_restrict {M : Marks G.Pt E} {N : Marks G.Pt D}
    {F : DisplayMap D E} (h : M.restrict F = N) (X) :
    M.orders.denom (F.obj X) = N.orders.denom X := by
  subst N
  ext
  rw [Orders.mem_denom,Orders.mem_denom]
  constructor
  · intro h
    induction h with
    | basic h => exact .basic h
    | mul _ _ a b => exact .mul a b
    | dvd h _ a => exact .dvd h a
  · suffices ∀ y : X.base.unop, (M.restrict F).orders.Denom X y →
        M.orders.Denom (F.obj X) y from this _
    intro y h
    induction h with
    | basic h => exact .basic h
    | mul _ _ a b => exact .mul a b
    | dvd h _ a => exact .dvd h a

lemma enter_image (M : Approvals D) {X : E.Test} (F H : DisplayMap E D)
    (f : F.obj X ⟶ H.obj X) (hf : baseMap f = 𝟙 _) :
    M.approved (F.obj X) = M.approved (H.obj X) := by
  rw [← M.image f,hf]
  rw [unop_id,show Component.map _ = id from funext Component.map_id]
  exact Set.image_id _

variable [ContinuousConstSMul G.Z G.Pt]

lemma base_turn (o : G.Retained) (z : G.Z) (i) :
    (Pattern.baseOn (o.slot i)).turn z = Pattern.baseOn (o.slot i) := by
  apply Pattern.ext
  · ext p; exact o.smul_mem_iff z
  · funext p; exact mul_zero _

lemma patch_turn {M : Marks G.Pt D} {F : DisplayMap D D} (o : G.Retained) (z : G.Z)
    (h : ∀ a, (M.ord a).restrict F = M.ord (a.turn z)) (i) :
    (M.patch (o.slot i)).restrict F = M.patch (o.slot i) := by
  rw [← Marks.restrict_patch, Marks.patch, Marks.patch, Marks.m, Marks.restrict_ord, h,
    base_turn]; rfl

namespace Game

variable {g : Game G k} {A : Arena G} {s : Scores A g.R}

public lemma SingleRules.setupRules (h : g.SingleRules s) (a : g.SingleOrderRules s) :
    g.XSetupRules s where
  good α := Orders.setup_good (g.xOrders s) α a.xOK.law a.xOK.gates
  works o := {
    compatible := fun _ => Set.Subset.rfl
    turn := fun z => (a.xTurn z).setup (approval (m := g.xMarks s o) (n := g.xMarks s o)
      (F := g.diagram.map (Context.shift _ z))
      (patch_turn (M := g.single s) o z (fun _ => h.single_turn _ z))) }
  compare _ _ hw :=
    (Marks.comparable_of_eq (F := DisplayMap.id _) rfl h.single h.single).setup hw.compatible

namespace CurveRules

variable (h : g.CurveRules s) (r : Bool) (o : G.Retained)
include h

public lemma line_enter :
    (g.line r s true).restrict (g.enter r) = g.single s := by
  let F := g.curve r
  refine Marks.ext fun p => Display.Eqn.ext fun X => ?_
  rw [Marks.restrict_ord]
  change ((g.line r s true).ord p).on ((g.enter r).obj X) = _
  rw [h.line_on]
  have e := ((g.single s).ord p).map (F.P.unit X)
  rw [F.P.unit_base, map_coeff_id] at e
  exact e.symm

lemma marks_enter (i) :
    (g.cMarks r s o i).restrict (g.enter r) = g.xMarks s o i :=
  congrArg (fun M : Marks G.Pt _ => M.patch (o.slot i)) (h.line_enter r)

lemma marks_relax (i) :
    (g.cMarks false s o i).restrict (g.relaxStage true _) = g.cMarks true s o i :=
  congrArg (fun M : Marks G.Pt _ => M.patch (o.slot i)) (h.line_relax true)

lemma marks_turn (z : G.Z) (i) :
    (g.cMarks r s o i).restrict ((g.curve r).sub true (Context.shift _ z)) =
      g.cMarks r s o i :=
  patch_turn (M := g.line r s true) (F := (g.curve r).sub true (Context.shift _ z))
    o z (fun _ => (h.laws r true).turn _ z) i

lemma c_ap_turn (z : G.Z) (X) :
    (g.cMarks r s o).approvals.approved (((g.curve r).sub true (Context.shift _ z)).obj X)
      ⊆ (g.cMarks r s o).approvals.approved X :=
  approval (h.marks_turn r o z) X

lemma via_ap_turn (z : G.Z) (X) :
    (g.viaAp r s o).approved ((g.diagram.map (Context.shift _ z)).obj X) ⊆
      (g.viaAp r s o).approved X := by
  have he := enter_image (g.cMarks r s o).approvals
    ((g.enter r).comp ((g.curve r).sub true (Context.shift _ z)))
    ((g.diagram.map (Context.shift _ z)).comp (g.enter r))
    (g.enterMap r (Context.shift _ z) X)
    (g.enterMap_base ..)
  exact he.symm.subset.trans (h.c_ap_turn r o z ((g.enter r).obj X))

end CurveRules

namespace CurveRules

variable (h : g.CurveRules s) (r : Bool) (o : G.Retained)
include h

lemma c_ap_relax (X) :
    (g.cMarks false s o).approvals.approved ((g.relaxStage true _).obj X) ⊆
      (g.cMarks true s o).approvals.approved X :=
  approval (h.marks_relax o) X

lemma pow_ap_relax (n X) :
    (g.powAp false s o n).approved ((g.relaxStage true _).obj X) ⊆
      (g.powAp true s o n).approved X := by
  intro c hc
  rw [mem_powAp] at hc ⊢
  obtain ⟨i,hc⟩ := hc
  exact ⟨i, h.c_ap_relax o _ hc⟩

lemma pow_ap_sub {m n} (u : free G.Z m ⟶ free G.Z n) (X) :
    (g.powAp r s o n).approved (((g.curve r).sub true u).obj X) ⊆
      (g.powAp r s o m).approved X := by
  intro c hc
  rw [mem_powAp] at hc ⊢
  obtain ⟨i,hc⟩ := hc
  have he : u ≫ (coord _ i).toOne =
      (coord _ (u.label i).leg).toOne ≫ Context.shift _ (u.label i).z := by
    refine Context.hom_ext fun j => ?_
    rw [comp_shift_label, comp_label]
    simp only [Label.toOne_label, Subst.pull_coord]
    ext <;> simp
  change c ∈ (g.cMarks r s o).approvals.approved ((((g.curve r).sub true u).comp
    ((g.curve r).sub true (coord _ i).toOne)).obj X) at hc
  rw [← Frame.sub_comp, he, Frame.sub_comp] at hc
  exact ⟨_, h.c_ap_turn r o (u.label i).z _ hc⟩

public lemma setupRules (a : g.OrderRules s) : g.SetupRules s where
  toXSetupRules := h.toSingleRules.setupRules a.toSingleOrderRules
  cGood r _ := (g.yOrders r s true).setup_good _ (a.yOK ..).law (a.yOK ..).gates
  powerGood r _ P := (g.powerOrders r s true P).setup_good _ (a.powerOK ..).law (a.powerOK ..).gates
  via r o := {
    compatible := approval (h.marks_enter r o)
    turn := fun z => (a.xTurn z).setup (h.via_ap_turn r o z) }
  enter r _ := (Marks.comparable_of_eq (h.line_enter r) (h.laws r true).unary h.single).setup
    (fun _ => Set.Subset.rfl)
  exact r _ X := Deco.ext (denom_restrict (h.line_enter r) X) rfl rfl
  marksEnter := h.marks_enter
  marksRelax := h.marks_relax
  cTurn r o z := (a.yTurn r true z).setup (h.c_ap_turn r o z)
  cRelax o := (a.yRelax true).setup (h.c_ap_relax o)
  viaRelax o :=
    (Marks.comparable_of_eq (F := DisplayMap.id _) rfl h.single h.single).setup
      (fun X => h.c_ap_relax o ((g.enter true).obj X))
  powerSub r o _ _ f := (a.powerSub r true f).setup (h.pow_ap_sub r o f.sub)
  powerRelax o P := (a.powerRelax true P).setup (h.pow_ap_relax o _)
  powerCoord r o P i := (a.powerCoord r true P i).setup
    (fun X c hc => (mem_powAp r o X c).mpr ⟨i,hc⟩)
  powerOne r o := (a.powerOne r true).setup (fun X => (powAp_one r o X).ge)
  powerOneSymm r o := (a.powerOneSymm r true).setup (fun X => (powAp_one r o X).le)

end CurveRules
end Game
end OAI.NumberTheory.Langlands.FundamentalCurve
