module

public import OAI.NumberTheory.Langlands.Rules
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.CurveRules
import OAI.NumberTheory.Langlands.OrdersTransport
import OAI.NumberTheory.Langlands.BracketMarks
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Frame.PatternLaws.PullExists
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.FracRestrict

/-! # Verification of order comparison, using the laws of the curve -/

open CategoryTheory OAI.NumberTheory.Langlands.HeckeLFunctions
open scoped CompactlySupported

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Sites Context

variable {G : Ground} [ContinuousConstSMul G.Z G.Pt]

section

variable {k : Type} [CommRing k]

namespace Marks.Fracs

variable {D : Display k} {M : Marks G.Pt D}

omit [ContinuousConstSMul G.Z G.Pt] in
lemma orders_ok [T2Space G.Pt] [LocallyCompactSpace G.Pt] (h : M.Fracs) :
    M.orders.OK :=
  ⟨h.orders_law, h.orders_gates, h.brackets⟩

lemma turn_comparable [IsSite D] (h : M.Fracs) {z : G.Z} {F : DisplayMap D D}
    (he : ∀ a, (M.ord a).restrict F = M.ord (a.turn z)) :
    M.orders.Comparable M.orders F (G.turn z) := by
  obtain ⟨φ, hm, hf, hb⟩ := (G.ptTwist z).exists_map (U := Set.univ) (Set.subset_univ _)
  have ht : M.Transforms M F φ := by
    refine ⟨hm, fun s => ?_⟩
    obtain ⟨t, ht⟩ := hb s
    refine ⟨t, fun p hp hs => ?_⟩
    obtain ⟨hs', ht'⟩ := ht p hp hs
    exact ⟨hs', (he _).trans (congrArg M.ord ht')⟩

  have et : G.turn z = (CcOn Set.univ).subtype.comp (φ.comp (ccFull G.Pt)) := by
    ext p x
    exact (hf (ccFull G.Pt p) x).symm
  rw [et]
  exact comparable_to_full (comparable_from_full (ht.comparable h h))

end Marks.Fracs

namespace Sites.Frame

open Permission

private lemma fracs_res {D E : Display k} [IsSite D] [IsSite E]
    {Y : Type} [TopologicalSpace Y] {M : Marks Y D}
    (F : DisplayMap E D) (h : M.Fracs) :
    (M.restrict F).Fracs where
  toLaw := h.toLaw.restrict F
  inv ha := by
    obtain ⟨_, hk⟩ := (h.inv ha).exists_pair
    have := (hk.map (fun i => i.restrict F) (Frac.restrict_mul F)).isInvertible
    rw [Frac.restrict_frac, Frac.restrict_frac] at this
    exact this

variable {F : Frame k G.Z} [F.Vertical] {sep : Bool}
variable {M : Marks G.Pt (F.stage sep (free G.Z 1))}
variable {N : Marks G.Z (F.stage sep (free G.Z 2))}

namespace PatternLaws

variable (hh : F.PatternLaws sep M N)
include hh

lemma fracs (P : Permission G.Z) (i) :
    (F.powerMarking sep M N P i).Fracs := by
  cases i with
  | unary i => exact fracs_res _ hh.unary
  | graph a => exact fracs_res _ hh.binary

lemma orders_ok [T2Space G.Pt] [LocallyCompactSpace G.Pt] (P : Permission G.Z) :
    (F.powerOrders sep M N P).OK :=
  let A := F.powerMarking sep M N P
  ⟨A.orders_law (hh.fracs P), A.orders_gates (hh.fracs P), A.brackets (hh.fracs P)⟩


lemma cmp_coord (P : Permission G.Z) (i) :
    M.orders.Comparable (F.powerOrders sep M N P)
      (F.sub sep (coord P.ctx i).toOne) (P.unary G.Pt i) := by
  let A := F.powerMarking sep M N P
  exact A.comparable_to_marker (hh.fracs P) (.unary i)
    (Marks.comparable_from_full
      ((Marks.transforms_of_eq rfl).comparable hh.unary (hh.fracs P (.unary i))))

omit hh [F.Vertical] [ContinuousConstSMul G.Z G.Pt] in
private lemma coord_one_id :
    F.sub sep (coord (single G.Z).ctx 0).toOne = DisplayMap.id _ := by
  have he : (coord (single G.Z).ctx 0).toOne = 𝟙 _ := by
    refine Context.hom_ext (fun i => ?_)
    obtain rfl : i = 0 := Subsingleton.elim ..
    rfl
  rw [he, sub_id]

lemma cmp_one :
    M.orders.Comparable (F.powerOrders sep M N (single G.Z))
      (DisplayMap.id _) (unaryEquiv G.Z G.Pt).toLinearMap := by
  have := hh.cmp_coord (single G.Z) 0
  rw [coord_one_id] at this
  exact this

lemma cmp_one_symm :
    (F.powerOrders sep M N (single G.Z)).Comparable M.orders
      (DisplayMap.id _) (unaryEquiv G.Z G.Pt).symm.toLinearMap := by
  let P := single G.Z
  let i : P.Marker := .unary 0
  let A := F.powerMarking sep M N P
  have he : ((A i).restrict (DisplayMap.id _)) = M := by
    change ((M.restrict _).restrict _) = M
    rw [coord_one_id]
    rfl
  let := hh.unary.orders_law
  refine Marking.comparable_from (fun _ _ h => h.1 0) ?_
  rintro (j | a)
  · obtain rfl : j = 0 := Subsingleton.elim ..
    have hp : (unaryEquiv G.Z G.Pt).symm.toLinearMap.comp (i.incl G.Pt) =
        (CcOn Set.univ).subtype := by
      refine LinearMap.ext fun p => ?_
      exact (unaryEquiv G.Z G.Pt).left_inv p.val
    rw [hp]
    exact Marks.comparable_to_full
      ((Marks.transforms_of_eq he).comparable (hh.fracs P i) hh.unary)
  · exact isEmptyElim (α := PairIdx 1) a

end PatternLaws

end Sites.Frame

end

namespace Game

variable {k : Type} [Field k] {g : Game G k} {A : Arena G} {s : Scores A g.R}

public lemma SingleRules.orderRules [T2Space G.Pt] [LocallyCompactSpace G.Pt]
    (h : g.SingleRules s) : g.SingleOrderRules s where
  xOK := h.single.orders_ok
  xTurn z := h.single.turn_comparable (fun _ => h.single_turn _ z)

namespace CurveRules

variable (h : g.CurveRules s)
include h

public lemma line_relax (sep : Bool) :
    (g.line false s sep).restrict (g.relaxStage sep _) =
      g.line true s sep := by
  refine Marks.ext fun a => Display.Eqn.ext fun X => ?_
  change ((g.line false s sep).ord _).on _ = _
  rw [h.line_on, h.line_on]
  rfl

lemma plane_relax (sep : Bool) :
    (g.plane false sep).restrict (g.relaxStage sep _) =
      g.plane true sep := by
  refine Marks.ext fun a => Display.Eqn.ext fun X => ?_
  change ((g.plane false sep).ord _).on _ = _
  rw [h.plane_on, h.plane_on]
  rfl

lemma power_relax (sep : Bool) (P : Permission G.Z) (i) :
    (g.powerMarking false s sep P i).restrict (g.relaxStage sep _) =
      g.powerMarking true s sep P i := by
  cases i with
  | unary _ =>
    change _ = (g.line true s sep).restrict _
    rw [← h.line_relax]
    rfl
  | graph _ =>
    change _ = (g.plane true sep).restrict _
    rw [← h.plane_relax]
    rfl

lemma power_quot (res : Bool) (P : Permission G.Z) (i) :
    (g.powerMarking res s true P i).restrict ((g.curve res).quot _) =
      g.powerMarking res s false P i := by
  cases i with
  | unary _ =>
    change _ = (g.line res s false).restrict _
    rw [← h.line_quot]
    rfl
  | graph _ =>
    change _ = (g.plane res false).restrict _
    rw [← h.plane_quot]
    rfl

variable [T2Space G.Pt] [LocallyCompactSpace G.Pt] [G.Places] [G.IntersectionRules]

public lemma orderRules : g.OrderRules s where
  toSingleOrderRules := h.toSingleRules.orderRules
  yOK _ _ := (h.laws _ _).unary.orders_ok
  yTurn res sep z :=
    (h.laws _ _).unary.turn_comparable (fun _ => (h.laws res sep).turn _ z)
  yEval _ := Marks.comparable_of_eq rfl h.single (h.laws _ _).unary
  yQuot _ := Marks.comparable_of_eq (h.line_quot _) (h.laws _ _).unary (h.laws _ _).unary
  powerFracs res sep := (h.laws res sep).fracs
  powerOK res sep := (h.laws res sep).orders_ok
  powerSub res sep _ _ f :=
    ((h.laws res sep).divPull_ok f).1.comparable
      ((h.laws _ _).fracs _) ((h.laws _ _).fracs _)

  powerQuot res P :=
    Permission.Marking.comparable_of_eq (h.power_quot res P)
      ((h.laws _ _).fracs _) ((h.laws _ _).fracs _)
  yRelax _ := Marks.comparable_of_eq (h.line_relax _) (h.laws _ _).unary (h.laws _ _).unary
  powerRelax sep P :=
    Permission.Marking.comparable_of_eq (h.power_relax sep P)
      ((h.laws _ _).fracs _) ((h.laws _ _).fracs _)
  powerCoord res sep := (h.laws res sep).cmp_coord
  powerOne res sep := (h.laws res sep).cmp_one
  powerOneSymm res sep := (h.laws res sep).cmp_one_symm

end CurveRules

end Game

end OAI.NumberTheory.Langlands.FundamentalCurve
