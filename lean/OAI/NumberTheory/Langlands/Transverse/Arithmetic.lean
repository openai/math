module

public import OAI.NumberTheory.Langlands.Transverse.Rank
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.RedTensor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalProfile

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopeTensor.EvalProfileTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.ArithLoom
import OAI.NumberTheory.Langlands.Transverse.Window

/-!
# P1 calculus:transverse, arithmetic bundles

All windows and evaluations. Uses the kit for multiplicativity
of local profiles, via its closure theorem `SlopeTensor.proved`.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Transverse

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {X : R.B} {m : ℕ}

@[expose] public section

/-- Projecting U⊗C to selected slices, on a window at a place. -/
def Splinter.onRed (p : Splinter X m) (I : Finset (Fin m)) (v : Place R)
    (a b : ℝ) (U : Sb (v.red a b X)) :
    Sb (v.red a b (bipro (fun _ : I => p.S))) :=
  ((v.red a b).map (p.row I)).push ((v.redTensor a b).cyl p.C U)

structure ArithSplitting (p : Splinter X m) : Prop where
  aux : p.C.rank = 1
  slice : p.S.rank = X.rank / m
  neutral : NeutralTensor R → X.Neutral → p.C.Neutral ∧ p.S.Neutral
  generic (I : Finset (Fin m)) (U : Sb X.gen) :
    Sharp I X.rank (R.rank U.obj) (R.rank (p.image R.genT I U).obj)
  window (I : Finset (Fin m)) (v : Place R) (a b : ℝ)
      (e : v.Eval) (t : ℝ) (U : Sb (v.red a b X)) :
    Sharp I X.rank (e.slope U.obj t) (e.slope (p.onRed I v a b U).obj t)

end

theorem neutral_plan [NeutralTensor R] (nx : X.Neutral) {N : R.B} (hn : N.Neutral) :
    (plan X N m).C.Neutral ∧ (plan X N m).S.Neutral := by
  have nc (n) : (cell X N n).Neutral := by
    induction n with
    | zero => exact hn
    | succ n ih => exact ih.tensor nx
  refine ⟨?_, nc _⟩
  let f : Fin m → R.N := fun _ => ⟨_,nc (m-1)⟩
  have hb : (R.nIncl (bipro f)).Neutral := (bipro f).2
  exact hb.of_iso (((R.obj.map_isIso (R.nIncl.biproIso f).hom_isIso).iso).symm)

attribute [local instance] Place.loom_bound

section
variable [SlopeTensor R]

theorem degenerate (v : Place R) (e : v.Eval) (a b : ℝ) (h : b ≤ a)
    (U : Sb (v.red a b X)) (t : ℝ) : e.slope U.obj t = 0 := by
  have ht : e.trace U.obj = fun _ => 0 := by
    funext d
    apply le_antisymm
    · refine (e.trace_le_of_monic U.incl_monic d).trans ?_
      change e.trace (v.reduce a b X.obj) d ≤ _
      rw [e.trace_reduce,e.trace_of_nonpos _ ((min_le_right ..).trans (sub_nonpos.mpr h))]
    · exact e.trace_nonneg ..
  simp [Place.Eval.slope,ht]

theorem arithmetic_plan (hx : 0 < X.rank) (hm : 0 < m)
    {N : R.B} (hn : N.rank = charge m X.rank)
    (nn : NeutralTensor R → X.Neutral → N.Neutral) :
    ArithSplitting (plan X N m) := by
  have s : Sized (len R.G) := ⟨R.rank_unit,R.rank_tensor⟩
  obtain ⟨aux,slice,generic⟩ := plan_generic R.genT (X := X) (N := N) s hm hx hn
  refine ⟨aux,slice,fun nt nx => neutral_plan nx (nn nt nx),generic,?_⟩
  intro I v a b e t U
  rcases le_or_gt b a with h|h
  · rw [degenerate v e _ _ h, degenerate v e _ _ h]
    have nn : (0:ℝ) ≤ I.card / m := by positivity
    simp [Sharp,nn]
  obtain ⟨U,rfl⟩ := (v.shunt a b X).surjective U
  rw [Splinter.onRed, ← v.shunt_cyl,← v.shunt_map,v.shunt_slope,v.shunt_slope]
  have hd := sub_pos.mpr h
  exact plan_profile (v.loom_window _ hd)
    (ρ := fun A : R.B => A.rank) (s.weighting R.genT)
    (v.loom_profile _ hd e) hm hx hn I t U

end

public theorem arith_profile_bounds (v : Place R) (a b : ℝ)
    (e : v.Eval) (t : ℝ) (U : Sb (v.red a b X)) :
    e.slope U.obj t ∈ Set.Icc 0 X.rank := by
  have := SlopeTensor.proved R
  refine ⟨e.slope_nonneg .., ?_⟩
  rcases le_or_gt b a with h|h
  · rw [degenerate v e _ _ h]
    exact R.rank_nonneg _
  obtain ⟨U,rfl⟩ := (v.shunt a b X).surjective U
  rw [v.shunt_slope, ← v.loom_profile _ (sub_pos.mpr h) e X]
  exact (e.length.profile_sub _ _).trans (e.length.profile_le_initial _ _)

/-- P1 calculus:transverse, arithmetic bundles. A positive size is
required with a neutral representative in the neutral case.
(This follows just from neutral representatives as supplied by ribbons.) -/
public theorem transverse_arithmetic
    (sizes : ∀ a : ℝ, 0 < a → ∃ N : R.B, N.rank = a ∧
      (NeutralTensor R → X.Neutral → N.Neutral))
    (hx : 0 < X.rank) (hm : 0 < m) :
    ∃ p : Splinter X m, ArithSplitting p := by
  obtain ⟨N,hn,nn⟩ := sizes _ (charge_pos hx hm)
  have := SlopeTensor.proved R
  exact ⟨_, arithmetic_plan hx hm hn nn⟩

end OAI.NumberTheory.Langlands.Transverse
