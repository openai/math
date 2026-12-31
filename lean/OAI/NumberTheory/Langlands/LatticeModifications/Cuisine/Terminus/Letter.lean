module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus.Relay
public import OAI.NumberTheory.Langlands.LatticeModifications.Salad
public import OAI.NumberTheory.Langlands.LatticeModifications.XPPost
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Wealth

import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Unary letter

An axis given by unary receipt plates. Its salad
is the unary axis used in peel.

Theorem: for a lens, `Monochrome` follows from
being able to post the corresponding letters
(see `../../XPPost`: lines match on plain words,
post on strips). The lines need only match on
the restricted face; the projector itself is joint.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus

open PIT Supply Emission Tide
open scoped Ac

variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K]
variable {I J Z : Type} {x : Lot K I} {y : Lot K J}


structure Letter (x : Lot K I) where
  plate : ℚ → Plate x.v.lamp

def Letter.axis (a : Letter x) : Axis x :=
  ⟨fun b => (a.plate b).salad x.U⟩

open Projector

variable {b : x.U.Branch y.U}
variable {P : Projector x y b} (h : P.Plugged) {u : P.Band}
variable {R : Region x.M} {R' : Region y.M} {sx : Plate x.v.lamp} {sy : Plate y.v.lamp}
variable {m : Batch x.M.N} {n : Batch y.M.N}

def Issues (P : Projector x y b) (R : Region x.M) (R' : Region y.M) :=
  ∀ᶠ i in x.U.f, ∀ h, (P.scope.foot i h).lens.Issues (R i) R'



omit [Serre.Available] in
private theorem paints_total {C D H : Ac} [Abel C] [Abel D] [Abel H]
    {X X' : C} {Y Y' : D} {L : AF C H} {F : AF D H} (hl : L.Exact) (hr : F.Exact)
    (g : IsoA X X') (j : IsoA Y Y') {s t}
    (i : IsoA (L X') (F Y'))
    (p : Paints L F i (g.hom.push s) (j.hom.push t)) :
    Paints L F ((L.iso g).trans (i.trans (F.iso j).symm)) s t := by
  change (L.map g.hom ≫ₐ (i.hom ≫ₐ F.map j.inv)).push _ = _
  rw [Mor.seq_push, ← hl.sub_push, Mor.seq_push, p, ← hr.sub_push, ← Mor.seq_push,
    j.hom_inv, Mor.aid_push]

theorem salad_spot {q q' : Qty}
    (wx : Wealth x.M) (wy : Wealth y.M)
    (px : x.v.Posts x.hedge.st R q sx) (py : y.v.Posts y.hedge.st R' q' sy)
    (post : Issues P R R') (lines : P.Lines sx sy)
    (sw : Swarm x.hedge.st q m) (tw : Swarm y.hedge.st q' n)
    {i} (l : (Bight.lens h).spots m n i) :
    Paints h.flash.left (Flash.right b y.H) i
      (sx.salad x.U q m) (sy.salad y.U q' n) := by
  obtain ⟨u,s,ha,rfl⟩ := l
  have e := s.post h px py post lines sw tw (sw.forms wx) (tw.forms wy)
  rw [Flash.Place.total]
  refine paints_total h.flash.left_scales.exact (Flash.right_scales ..).exact _ _ _ ?_
  rw [Plate.salad, Plate.salad, morsel, morsel, ULPlan.totalSub_hom, ULPlan.totalSub_hom]
  exact e

/-! Through restriction to a slot. -/

def project (P : Projector x y b) (S : Finset ℕ) :
    Projector (edgeLot x S) (edgeLot y S) b :=
  ⟨P.scope⟩

variable (S : Finset ℕ)

include h in
theorem project_plug : (project P S).Plugged := ⟨h.whole,h.one⟩

def project_band (u : P.Band) : (project P S).Band :=
  ⟨u.atRow,u.good,u.large⟩

def project_strip (s : Strip u m n) : Strip (project_band S u) m n :=
  ⟨s.pkt,s.left,s.right⟩

theorem project_spot {i} (l : (Bight.lens h).spots m n i) :
    (Bight.lens (project_plug h S)).spots m n i := by
  obtain ⟨u,s,ha,rfl⟩ := l
  exact ⟨_,project_strip S s,ha,rfl⟩

def Posts (pose : Qty → ℚ → Prop) (R : Region x.M) (a : Letter x) :=
  ∀ {q d}, pose q d → x.v.Posts (edge x S) R (q.onSlots S) (a.plate d)

/-- Line agreement only on this side of the block. -/
def Legible (P : Projector x y b) (pose : Qty → ℚ → Prop)
    (a : Letter x) (a' : Letter y) :=
  ∀ {q d}, pose q d → (project P S).Lines (a.plate d) (a'.plate d)

variable {S} {pose : Qty → ℚ → Prop} {a : Letter x} {a' : Letter y}


theorem monochrome_lens
    (wx : Wealth x.M) (wy : Wealth y.M)
    (px : Posts S pose R a) (py : Posts S pose R' a')
    (post : Issues P R R')
    (lines : Legible S P pose a a') :
    Monochrome (Bight.lens h) S pose a.axis a'.axis := by
  intro q d p m n i sw tw l
  have e := salad_spot (project_plug h S) wx wy (px p) (py p)
    post (lines p) sw tw (project_spot h S l)
  exact e

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus
