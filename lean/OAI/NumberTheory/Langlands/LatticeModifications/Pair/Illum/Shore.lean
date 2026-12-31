module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Auction
public import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Estate
import OAI.NumberTheory.Langlands.LatticeModifications.Hold.EstateFacts

/-!
# Unary Grade receipt waves
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT Cuisine DG
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {f : Starlight} {U : UFrame I} {m : f.records I}


open Hold

variable [Serre.Available.{0}]

variable {F : Face} {O : Objective (f.years I) U F m}

namespace Objective
variable (O)

abbrev year (p : O.Token) := p.val.tag.year

theorem width_plate (p : O.Token) :
    (O.plate p).tag.width = O.w p := by
  change 0 + 0 + O.w p = _
  simp only [zero_add]

theorem fee_plate (p : O.Token) :
    (O.plate p).tag.yaw = O.fee p := by
  change 0 + 0 + O.fee p = _
  simp only [zero_add]

variable (s : Staffed (f.years I) U m F)
include s

theorem wave (p : O.Token) (white : F.White (O.w p)) :
    Wave _ U m F (O.plate p).box (O.w p) (O.year p) (O.wt p) := by
  have := s.stack_wave s.canon O.root.1.property
    (q := p.val) p.ok.1 (show F.White (0 + O.w p) by simpa only [zero_add] using white)
  change Wave _ U m F (O.plate p).box (0 + O.w p) (0 + O.year p)
    (rank _ U (PIT.Batch.unit _) * O.wt p) at this
  simpa only [zero_add, rank_unit, one_mul] using this

end Objective

variable [Db.Law] {a : O.Scope} (g : Focus O)

theorem Focus.wave (s : Staffed (f.years I) U m F)
    (i : a.Eye) (white : F.White i.w) :
    Wave _ U m F (g.rootSlate i).box i.w (O.year i.p) 1 := by
  have h := O.wave s i.p white
  rw [i.rank] at h
  exact h

variable {G H : Face} {P : Objective (f.years I) U G m} {b : P.Scope}

theorem Focus.mul_wave (h : Focus P) (e : Estate (f.years I) U m F G H)
    (i : a.Eye) (j : b.Eye) (wi : F.White i.w) (wj : G.White j.w) :
    Wave _ U m H ((g.rootSlate i).box.mul (h.rootSlate j).box)
      (i.w+j.w) (O.year i.p + P.year j.p) 1 := by
  simpa only [one_mul] using! e.merge false (g.wave e.left i wi) (h.wave e.right j wj)

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
