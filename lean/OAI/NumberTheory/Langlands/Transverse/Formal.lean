module

public import OAI.NumberTheory.Langlands.GenericTensor
public import OAI.NumberTheory.Langlands.Length.WinProfile
public import OAI.NumberTheory.Langlands.Transverse.Rank

import OAI.NumberTheory.Langlands.GenericClosure
import OAI.NumberTheory.Langlands.Serre.AbelClosure
import OAI.NumberTheory.Langlands.FB.FormalLoom
import OAI.NumberTheory.Langlands.Transverse.Window
import OAI.NumberTheory.Langlands.Transverse.Average
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# P1 calculus:transverse, formal bundles (corrected)

In our encoding of local models (central parameters).
`transverse_formal` is relative to any system `GenericKit`
for taking generic fibers; existence of such a system
recalled here as `fiber_kit`.

The sharp estimate on generic cuts is asserted for evaluated ranks;
this is a correction to the manuscript. We include also how to
read this in ordinary ranks: one still gets a sharp bound, provided
the min in the comparator is taken *before* averaging.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Transverse

open CategoryTheory.Langlands

open scoped Ac
open MeasureTheory

public theorem fiber_kit : Nonempty GenericKit.{0} :=
  ⟨GenericKit.proved⟩

variable [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C]
    [Measured C] [LocalCore C] [LengthComplete C]
    [SemTensor C] [TailTensor C] {X : FB C} {m : ℕ}

@[expose] public section

/-- Projection after tensoring window cut with amplifier. -/
def Splinter.onWin (p : Splinter X m) (I : Finset (Fin m))
    (d : ℝ) (U : Sb (win d X)) :
    Sb (win d (bipro (fun _ : I => p.S))) :=
  ((win d).map (p.row I)).push (U.tensor ⊤)

structure FormalSplitting (p : Splinter X m) (r : ℝ) : Prop where
  pos : 0 < r
  slices : 0 < m
  rank (e : Langlands.Eval C) : genLen e (gen C X) = r
  aux (e : Langlands.Eval C) : genLen e (gen C p.C) = 1
  slice (e : Langlands.Eval C) : genLen e (gen C p.S) = r / m
  generic (e : Langlands.Eval C) (I : Finset (Fin m)) (U : Sb (gen C X)) :
    Sharp I r ((genLen e).sb U) ((genLen e).sb (p.image (genT C) I U))
  window (e : Langlands.Eval C) (I : Finset (Fin m)) (d t : ℝ) (U : Sb (win d X)) :
    Sharp I r ((evlen e).profile U.obj t) ((evlen e).profile (p.onWin I d U).obj t)

end

theorem sized (e : Langlands.Eval C) : Sized (genLen e) :=
  ⟨genLen_unit e, genLen_tensor e⟩

theorem formal_profile [QLinear (FB C)] (e : Langlands.Eval C)
    (hm : 0 < m) (hx : 0 < genLen e (gen C X))
    {N : FB C} (hn : genLen e (gen C N) = charge m (genLen e (gen C X)))
    (I : Finset (Fin m)) (d t : ℝ) (U : Sb (win d X)) :
    Sharp I (genLen e (gen C X)) ((evlen e).profile U.obj t)
      ((evlen e).profile ((plan X N m).onWin I d U).obj t) := by
  rcases le_or_gt d 0 with h|h
  · have z (Z : FB C) (V : Sb (win d Z)) : (evlen e).profile V.obj t = 0 := by
      apply le_antisymm _ ((evlen e).profile_nonneg _ _)
      refine ((evlen e).profile_sub _ _).trans ?_
      rw [(evlen e).profile_win, ite_eq_right (not_lt.mpr (h.trans (le_max_right ..)))]
    have nn : (0:ℝ) ≤ I.card / m := by positivity
    simp [z,Sharp,nn]
  have size (Z : FB C) : (evlen e).profile (win d Z) 0 = genLen e (gen C Z) := by
    rw [(evlen e).profile_win,max_self,ite_eq_left h,genLen_gen]
  exact plan_profile (FB.loom_window h) ((sized e).weighting (genT C)) size hm hx hn I t U

variable {r : ℝ}

/-- P1 calculus:transverse for formal bundles (central local models);
corrected over the generic fiber. -/
public theorem transverse_formal [QLinear C]
    (sizes : ∀ a : ℝ, 0 < a → ∃ N : FB C, ∀ e, evlen e (win 1 N) = a)
    (hr : 0 < r) (hx : ∀ e, genLen e (gen C X) = r) (hm : 0 < m) :
    ∃ p : Splinter X m, FormalSplitting p r := by
  obtain ⟨N,hn⟩ := sizes _ (charge_pos hr hm)
  have := FB.qlinear_win C
  have x (e) : 0 < genLen e (gen C X) := by rwa [hx]
  have n (e) : genLen e (gen C N) = charge m (genLen e (gen C X)) := by rw [hx,genLen_gen,hn]
  have g (e) := plan_generic (genT C) (sized e) (X := X) (N := N) hm (x e) (n e)
  refine ⟨plan X N m,hr,hm,hx,fun e => (g e).1,?_,?_,?_⟩
  · intro e; rw [← hx e]; exact (g e).2.1
  · intro e I U; rw [← hx e]; exact (g e).2.2 I U
  · intro e I d t U; rw [← hx e]; exact formal_profile e hm (x e) (n e) I d t U

namespace FormalSplitting

variable {p : Splinter X m} (h : FormalSplitting p r)

omit [SemTensor C] [TailTensor C] in
theorem average_const {Z : FG C} {a : ℝ} (hz : ∀ e, genLen e Z = a) :
    len (FG C) Z = a := by
  rw [← integral_genLen]
  simp [hz]

include h

public theorem ordinary_sizes :
    len (FG C) (gen C X) = r ∧
    len (FG C) (gen C p.C) = 1 ∧ len (FG C) (gen C p.S) = r / m :=
  ⟨average_const h.rank, average_const h.aux, average_const h.slice⟩

/-- Ordinary rank form: the comparator averages *after* taking min. -/
public theorem ordinary (I : Finset (Fin m)) (U : Sb (gen C X)) :
    let k := fun e => min ((genLen e).sb U / r) (I.card / m)
    let α := (len (FG C)).sb U / r
    Integrable k (evalLaw C) ∧
    (∫ e, k e ∂evalLaw C) ≤ min α (I.card/m) ∧
    (∫ e, k e ∂evalLaw C) - (len (FG C)).sb (p.image (genT C) I U) / r ∈
      Set.Icc 0 (Real.sqrt (α * (1 - α) / m) / 2) := by
  dsimp only [Length.sb]
  rw [← integral_genLen,← integral_genLen]
  refine Sharp.average _ h.slices (continuous_genLen _) (continuous_genLen _) ?_
    (fun e => h.generic e I U)
  exact fun e => ⟨div_nonneg ((genLen e).nonneg _) h.pos.le,
    (div_le_one h.pos).mpr (((genLen e).sb_le U).trans (h.rank e).le)⟩

/-- Original conclusion on any generic cut of constant evaluated rank. -/
public theorem original (I : Finset (Fin m)) (U : Sb (gen C X)) {a : ℝ}
    (hu : ∀ e, (genLen e).sb U = a) :
    Sharp I r ((len (FG C)).sb U) ((len (FG C)).sb (p.image (genT C) I U)) := by
  have avg : (len (FG C)).sb U = a := average_const hu
  simpa only [Sharp,avg,hu,integral_const,probReal_univ,one_smul] using (h.ordinary I U).2.2

end FormalSplitting
end OAI.NumberTheory.Langlands.Transverse
