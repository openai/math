module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Route
public import OAI.NumberTheory.Langlands.AF.Scales
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Flash.TotalFlare
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Flash.Tint
public import OAI.NumberTheory.Langlands.ULPlan.TotalSub
public import OAI.NumberTheory.Langlands.LatticeModifications.Spool
public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Beat
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Deficit
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.ULPlan.Sub

/-!
# Transport through tint-compatible edges
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sponge

/-!
## Matching ranks and gaps in the presence of common placement
-/

section
open Cuisine.Tide
open scoped Ac

variable {C D H : Ac} [Abel C] [Abel D] [Abel H] [Measured C] [Measured D] [Measured H]
variable {L : AF C H} {R : AF D H}
variable (l : L.Scales 1) (r : R.Scales 1)
include l r
variable {X : C} {Y : D} {i : IsoA (L X) (R Y)}
variable {A B : Sb X} {A' B' : Sb Y}

lemma paint_len (i : IsoA (L X) (R Y)) : len C X = len D Y := by
  rw [← l.len_eq, ← r.len_eq]
  exact (len _).iso i

lemma paint_rk (h : Paints L R i A A') : rk A = rk A' := calc
  _ = rk (L.sub A) := (l.sb_eq A).symm
  _ = rk (i.hom.push (L.sub A)) := (rk_monic i.hom_monic _).symm
  _ = rk (R.sub A') := congrArg _ h
  _ = _ := r.sb_eq _

lemma paint_gap (h : Paints L R i A A') (k : Paints L R i B B') :
    gap A B = gap A' B' := by
  have cap : Paints L R i (A ⊓ B) (A' ⊓ B') := by
    unfold Paints
    rw [l.exact.sub_inf, r.exact.sub_inf, i.hom_monic.push_inf, h, k]
  unfold gap
  rw [paint_rk l r h, paint_rk l r cap]

end

/-!
## Tint at row level gives matched total cuts
-/

section
open Emission Cuisine.Tide
open scoped Ac

variable [Serre.Available.{0}]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {A : I → Heart} {b : U.Branch V} {B : J → Heart}
variable {F : Flash A b B}
variable {X : ∀ i, (A i).C} {X' : ∀ j, (B j).C}

-- TotalSub variant of Tint.total, cf. ../Emission/Color.
lemma tintPaint {x : F.Place X X'} {s : ∀ i, Sb (X i)} {t : ∀ j, Sb (X' j)}
    (h : x.Tint s t) (hx : (Heart.plan U A).ok X) :
    Paints F.left (Flash.right b B) (x.total hx)
      ((Heart.plan U A).totalSub _ s) ((Heart.plan V B).totalSub _ t) := by
  rw [ULPlan.totalSub_eq _ _ hx, ULPlan.totalSub_eq _ _ (x.ok' hx)]
  unfold Paints
  simp only [Flash.Place.total, IsoA.trans, IsoA.symm, AF.iso]
  rw [F.left_scales.exact.sub_push, (Flash.right_scales b B).exact.sub_push,
    Mor.seq_push, ← Mor.seq_push (F.left.map _) (F.left.map _), ← AF.map_seq, IsoA.inv_hom,
    AF.map_aid, Mor.aid_push, Mor.seq_push, h.push hx]

end

/-!
## Rows matching every old cut
-/

section
open PIT Emission Emission.Projector Filter
open scoped Ac

variable [Serre.Available.{0}] {K : Ac.{0}} [Tensor K] {I J : Type}
variable {x : Lot K I} {y : Lot K J} {b : x.U.Branch y.U}
variable {P : Projector x y b} {u : P.Band}
variable {X Y : Batch x.M.N} {X' Y' : Batch y.M.N}

omit [Serre.Available] in
private lemma heq_chosen {C : Ac} [Abel C] {X Y : C} (m : Sb Y) :
    ∃ a : Sb X, X = Y → a ≍ m := by
  by_cases h : X = Y
  · subst Y; exact ⟨_, fun _ => .refl m⟩
  · exact ⟨⊥, fun k => (h k).elim⟩

theorem exists_tints (s : Strip u X X') (m : ∀ i, Sb (x.v.obj X i)) : ∃ n, s.Tints m n := by
  classical
  have row (i) (hi : u.atRow i) : ∃ (a : _) (w : _) (d : ∀ j, Sb (y.v.obj X' j)),
      (s.clasp i hi).Tints a w ∧ a ≍ m i ∧ ∀ᶠ j in (b.over i).f, w j ≍ d j := by
    obtain ⟨a, ha⟩ := heq_chosen (X := x.v.objRow i (s.pkt i hi).left) (m i)
    have k : ∃ w, (s.clasp i hi).Tints a w := by
      unfold Heart.Clasp.Tints
      simp_rw [eq_comm (a := Mor.push ..)]
      exact (Heart.plan (b.over i) y.H).sub_surjective (s.clasp i hi).obj _
    obtain ⟨w, hw⟩ := k
    choose d hd using (fun j => heq_chosen (X := y.v.obj X' j) (w j))
    refine ⟨a,w,d,hw,ha (congrArg (x.v.objRow i) (s.left i hi)), ?_⟩
    filter_upwards [s.right i hi] with j hj
    exact (hd j (congrArg (y.v.objRow j) hj.symm)).symm
  choose a w d hd using row
  let g (i : I) (j : J) := if hi : u.atRow i then d i hi j else ⊥
  refine ⟨fun j => g (b.base j) j, .of_forall fun i hi =>
    ⟨_, _, (hd i hi).1, (hd i hi).2.1, ?_⟩⟩
  filter_upwards [(hd i hi).2.2, b.back i] with j hj back
  simpa only [back, g, dite_eq_left hi] using hj

end

/-!
## Cushion through a lens

This file covers Step-level transport, assuming a compatibility on
the annual rows. Only the old side's `Lined` hypothesis is needed.
-/

section
open PIT Emission Emission.Projector Filter
open scoped Ac

variable [Serre.Available.{0}] {K : Ac.{0}} [Tensor K] {I J : Type}
variable {x : Lot K I} {y : Lot K J} {b : x.U.Branch y.U}
variable {P : Projector x y b} {u : P.Band}
variable {X Y : Batch x.M.N} {X' Y' : Batch y.M.N}

open Cuisine Cuisine.Tide

/-- Compatibility of tints with the fusion fringe. -/
def Dipping (s : Strip u X X') (v : Strip u Y Y') :=
  ∀ {m : Arm x.v.lamp X} {n : Arm y.v.lamp X'}, s.Tints m n →
    (s.mul v).Tints ((fusion x.M X Y).fringe m) ((fusion y.M X' Y').fringe n)

variable (h : P.Plugged)

include h
lemma strip_len (s : Strip u X X') (hx : (plank x.U x.v.lamp).ok (glow x.v.lamp X)) :
    len _ (meal x.U x.v.lamp X) = len _ (meal y.U y.v.lamp X') :=
  paint_len h.flash.left_scales (Flash.right_scales b y.H) ((s.place h).total hx)

variable {s : Strip u X X'} {v : Strip u Y Y'}
variable (d : Dipping s v)
variable (e : Lined x.U x.v.lamp (fusion x.M X Y))
variable {V : Sb (meal x.U x.v.lamp (X.mul Y))} {V' : Sb (meal y.U y.v.lamp (X'.mul Y'))}
variable (matchK : Paints h.flash.left (Flash.right b y.H)
  (((s.mul v).place h).total e.fitZ) V V')
variable {t δ : ℝ}
include e d matchK

theorem Cushion.back_dip (c : Cushion (fusion y.M X' Y') V' t δ) :
    Cushion (fusion x.M X Y) V t δ := by
  intro m
  obtain ⟨n, hn⟩ := exists_tints s m
  have lr := h.flash.left_scales
  have rr := Flash.right_scales b y.H
  rw [paint_rk lr rr (tintPaint (hn.tint h) e.fit),
    paint_gap lr rr (tintPaint ((d hn).tint h) e.fitZ) matchK]
  exact c n

theorem Physical.back_dip (c : Physical X' Y' V' t δ) :
    Physical X Y V t δ := by
  unfold Physical
  rw [strip_len h s e.fit, strip_len h v e.fitY]
  exact Cushion.back_dip h d e matchK c

end

end OAI.NumberTheory.Langlands.LatticeModifications.Sponge
