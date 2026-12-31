module

public import OAI.NumberTheory.Langlands.LatticeModifications.AuthPositive.Active
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Recognize
import OAI.NumberTheory.Langlands.Obs
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Deal.RegisterOps
import OAI.NumberTheory.Langlands.PriceCuts
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Separate positivity
-/

public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.AuthPositive

open Pair
open scoped Ac

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
  {x : Hall S} {y : Hall S} {M : Type} [GeneralizedBooleanAlgebra M]
  {d : Deal x y M} {bank : Bank S}

private theorem phase {C : TriCat.{0}} (P : Price C) {X Y Z : C}
    (t : C.ext X Y Z)
    (y : P.Ioc (-5/100) (5/100) Y) (z : P.Ioc (-5/100) (5/100) Z) :
    P.Ioc (-105/100) (5/100) X := by
  have s := C.shift_neg_one Z
  have u := t.rot' s
  exact ⟨P.high_ext u ((P.high_susp s).mp (P.high_mono z.1 (by norm_num)))
      (P.high_mono y.1 (by norm_num)),
    P.low_ext u (P.low_shift s z.2 (by norm_num)) y.2⟩

private theorem cohom {F T : x.cat.ac} {a} (i : x.ix) {f : Mor F (x.w a)} {b : Mor (x.w a) T}
    (t : x.cat.tri f.untri b.untri)
    (h : (x.view i).Cohom) (src : (x.atom i).Pos (x.w a)) (tgt : (x.atom i).Pos T)
    {e : ℝ} (err : len x.coeff ((x.atom i).output b).range.quot = e) :
    Above (x.view i) (-1) (x.cat.unpack F) ∧
    Below (x.view i) 0 (x.cat.unpack F) ∧
    len x.coeff (obs (x.view i) (x.cat.unpack F) 1) = e := by
  have s := t.ext.rot' (x.cat.shift_neg_one _)
  refine ⟨h.above s ((tgt.1.shift _).mono (by norm_num)) (src.1.mono (by norm_num)),
    h.below s ((tgt.2.shift _).mono (by norm_num)) src.2, ?_⟩
  obtain ⟨k,r⟩ := t.rot (x.cat.shift_one _)
  rw [Atom.output, ((x.atom _).run _).hom_epic.range_seq] at err
  exact ((len x.coeff).rk_epic (h.epic' r (src.1 _ (by norm_num)))).symm.trans (by
    rw [Length.rk_eq_quot_ker, ← (h.pair r).range]; exact err)

variable (hd : d.Good bank)
include hd

theorem positive {r : Atlas d} {u : Lifts r} (h : Offered u) :
    Positive u where
  display i j Ω p := ⟨(h j Ω).kernel hd p i, (h j Ω).coker hd p i⟩
  prices g hg := by
    have proj := hg.projects
    have src a : g.screen.Pos (x.cat.unpack (x.w a)) :=
      fun i => (hd.left.atom _).pos _
    have tgt j Ω : g.screen.Pos (x.cat.unpack (u.offer j Ω).tgt) :=
      fun i => (h j Ω).pos _
    exact {
      source a := proj.phases (src a)
      target j Ω := proj.phases (tgt j Ω)
      bound j Ω := by
        rw [← ((h j Ω).assembly _).attains]
        exact proj.cost_pos (tgt j Ω)
      fibre j Ω p _ _ t := ⟨phase _ t.ext (proj.phases (src _)) (proj.phases (tgt j Ω)),
        fun l => cohom (g.idx l) t (proj.sees.cohom l)
          ((hd.left.atom _).pos _) ((h j Ω).pos _) ((h j Ω).coker hd p _)⟩
    }

private theorem side [LengthComplete S] (climb : Climb (len S) (fun _ => True)) :
    Side d bank := by
  obtain ⟨r,a⟩ := passive hd climb
  obtain ⟨u,h,g⟩ := active hd a
  exact ⟨pencil hd, r, accounts hd a, u, g, positive hd h⟩

theorem witness [LengthComplete S] (climb : Climb (len S) (fun _ => True)) :
    Witness d bank :=
  ⟨side hd climb, side hd.swap climb⟩

end OAI.NumberTheory.Langlands.LatticeModifications.AuthPositive
