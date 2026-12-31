module

public import OAI.NumberTheory.Langlands.LMSPull
public import OAI.NumberTheory.Langlands.LMS.Sections

/-!
# Pullback of sections and disintegrations
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LMS

open MeasureTheory

universe u
variable {C D : Ac.{u}} [Tensor C] [Rows C] [Tensor D] [Rows D] {Ω : Type*}
  {S : LMS D} {L : Ω → LMS D}

lemma IsLatticeRel.restrictRows {R} (h : IsLatticeRel S L R) (F : RowFun C D) :
    IsLatticeRel (S.pull F) (fun i => (L i).pull F) (fun A => R (F.row A)) where
  zero _ := h.zero _
  shift hx := h.shift hx
  act e := h.act (F.rowIso e)
  sum p _ _ _ _ hx hy := h.act (F.sumIso p) (h.sum (F.same p) hx hy)
  mul hx hy := h.act (F.mulIso ..) (h.mul hx hy)
  sup hx hy := h.sup hx hy
  inf hx hy := h.inf hx hy

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def Disintegration.restrictRows (d : Disintegration S μ L) (F : RowFun C D) :
    Disintegration (S.pull F) μ (fun i => (L i).pull F) where
  rep x := d.rep x
  integrable_dist_sq x y := d.integrable_dist_sq x y
  integral_dist_sq x y := d.integral_dist_sq x y
  rep_zero _ := d.rep_zero _
  rep_shift x := d.rep_shift x
  rep_act e := d.rep_act (F.rowIso e)
  rep_sum p x y := (d.isLatticeRel.restrictRows F).sum p (d.rel_rep x) (d.rel_rep y)
  rep_mul x y := (d.isLatticeRel.restrictRows F).mul (d.rel_rep x) (d.rel_rep y)
  rep_sup x y := d.rep_sup x y
  rep_inf x y := d.rep_inf x y

variable [TopologicalSpace Ω]

def Sections.restrictRows (s : Sections S μ L) (F : RowFun C D) :
    Sections (S.pull F) μ (fun i => (L i).pull F) where
  toDisintegration := s.toDisintegration.restrictRows F
  Good x := s.Good x
  dense _ := s.dense _
  isLatticeRel := s.isLatticeRel.restrictRows F
  continuous_rk hx := s.continuous_rk hx
  continuous_dist hx hy := s.continuous_dist hx hy
  complete x := s.complete x

lemma Sections.AllBounded.restrictRows {s : Sections S μ L} (h : s.AllBounded) (F : RowFun C D) :
    (s.restrictRows F).AllBounded :=
  fun _ _ hx => h hx

end OAI.NumberTheory.Langlands.LMS
