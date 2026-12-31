module

import OAI.NumberTheory.Langlands.OC.MatBasic

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.LoadAway
public import OAI.NumberTheory.Langlands.OCGlobal
public import OAI.NumberTheory.Langlands.OC.Payment
public import OAI.NumberTheory.Langlands.OC.Window

/-!
# Making loads from matrix budgets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections

open OC
open scoped Ac

variable {s : Scale} {B : Base} (r : Realization s B) (X Y : Wire s)
  {F : LField}

def Off (v : Place F) (a : ℝ) (M : Mat X.space Y.space F)
    {D} (row : Mor (deck (B.place F v) (r.obj Y).obj) D) :=
  ∃ (Z : Wire s) (N : Mat Y.space Z.space v.Comp),
    Y.space.grade = Z.space.grade ∧ N.AtMost 0 ∧
    ((M.atPlace v).seq N).AtMost (a-2) ∧
    ∃ t, row = r.win v (-1) 1 Y Z N ≫ₐ t

variable [Arith.Coherent B.R] [PathAPI] [WinAPI]
  {ι : Type} (p : ι → Place F)
  (w : ∀ i, Wall (B.place F (p i)) (r.obj Y))
  (foot : ∀ i, (w i).Block → Prop)
  {M : Mat X.space Y.space F} {d : Divisor s F}

lemma loadsWindow (hx : (r.obj X).Neutral) (hm : M.Budget d) (hd : 0 ≤ d)
    (hc : ∀ i, d.coeff (p i) = 0)
    (ho : ∀ i q, ¬foot i q → Off r X Y (p i) 0 M ((w i).row q)) :
    Loads w foot (r.map X Y M).range d.deg := by
  rw [← (r.good F).twistLaw.deg]
  have pay := (r.good F).budget (A := X) (B := Y) hm
  refine loadsAway hx pay (fun i => r.away hd (hc i)) ?_
  intro i
  have g := r.win_law (p i) (-1) 1
  have b := hm.atMost (p i)
  rw [hc] at b
  refine ⟨r.win (p i) (-1) 1 X Y (M.atPlace _), ?_, ?_⟩
  · refine g.spec X Y hm.grade b M hm.admissible ?_ _ _ _ ?_
    · rw [sub_self]
      exact Mat.atMost_zero _
    · rw [Arith.Bundle.map_grow, Mor.seq_aid, pay.map_lift]
  · intro q far
    obtain ⟨Z,N,hg,hn,e,t,hr⟩ := ho i q far
    rw [hr, ← Mor.seq_assoc, ← g.seq X Y Z hm.grade hg b hn,
      g.zero X Z (hm.grade.trans hg) (e.mono (by norm_num [Arith.width])), Mor.zero_seq]

open Divisor

lemma loadsMatrix [AdeleBoxBound] (hx : (r.obj X).Neutral) (hm : M.Budget d)
    (hd : 0 ≤ d.deg) (v : Place F) (hv : ∀ i, p i ≠ v)
    (ho : ∀ i q, ¬foot i q → Off r X Y (p i) (d.coeff (p i)) M ((w i).row q)) :
    Loads w foot (r.map X Y M).range d.deg := by
  let e := single s v (d.deg / v.weight)
  have deg : e.deg = d.deg :=
    (deg_single ..).trans (mul_div_cancel₀ _ v.weight_pos.ne')
  have ec i : e.coeff (p i) = 0 := coeff_single_ne _ (hv i) _
  have en : 0 ≤ e := (single_nonneg _).mpr (div_nonneg hd v.weight_pos.le)
  obtain ⟨P⟩ := Payment.exists_payment (m := e-d) X.space (by rw [deg_sub, deg, sub_self])
  have eq : (r.map X Y (P.forward.seq M)).range = (r.map X Y M).range := by
    rw [(r.good F).seq (B := X) P.budget.admissible hm.admissible]
    exact (Payment.iso r X P).hom_epic.range_seq _
  have b := P.budget.seq hm
  rw [sub_add_cancel] at b
  rw [← eq, ← deg]
  refine loadsWindow r X Y p w foot hx b en ec ?_
  intro i q h
  obtain ⟨Z,N,g,n,off,hrow⟩ := ho i q h
  refine ⟨Z,N,g,n,?_,hrow⟩
  unfold Mat.atPlace
  rw [Mat.map_seq, Mat.seq_assoc]
  exact ((P.budget.atMost (p i)).seq off).mono (by rw [coeff_sub, ec]; linarith)

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
