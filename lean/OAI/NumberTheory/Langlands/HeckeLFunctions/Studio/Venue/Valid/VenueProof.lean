module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Studio.Venue
import OAI.NumberTheory.Langlands.HeckeLFunctions.Studio.Hall.Valid.AxisLaw
import OAI.NumberTheory.Langlands.HeckeLFunctions.Studio.Hall.Dispatch
import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Desk.Warm

/-!
# Venue produces valid colors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Studio.Venue.Valid

open FundamentalCurve Shadow Scope
open scoped Ac ENNReal

variable {C : Ac.{0}} [Tensor C] {S T : Scope C} {k : Type} [Field k]
  {U : Studio T k} {n : ℕ}

variable {V : U.Venue S n} (u : U.Valid) (v : V.Valid)
include u

theorem hall_valid : v.hall.Valid where
  laws := v.family.all.laws
  good := v.family.all.good
  play := v.family.all.play
  regular := v.family.all.regular
  carries := v.family.warmth.carries
  attained := v.attained
  scalar := v.scalar
  air := v.air
  here := v.here
  bound := v.bound
  rat hf hg := V.r.rat.mpr (v.finite hf hg)
  unary {j X Y f g} hf hg := by
    change V.r.total.cost f ≠ ⊤ ∧ (V.r.total.cost f).toReal = U.W.height g
    rw [v.per_total hf hg]
    have := u.laws
    exact ⟨ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (U.W.score.height_nonneg hg)⟩

theorem exists_law : ∃ a : v.hall.Action, a.Law := (v.hall_valid u).exists_law u

omit u in
theorem heats : v.hall.F.Heats v.hall.s := v.family.warmth.heats

omit u in
theorem pencils : v.hall.m.Pencils := v.family.all.pencils

variable {a : v.hall.Action} (l : a.Law)
include l

lemma other {i j} (hij : i ≠ j) {x} (hx : U.s.rat x) :
    (V.D.s (V.r.beam i)).height (a.axis j x) = 0 := by
  obtain ⟨I,hi⟩ := U.m.cover x
  obtain ⟨w,rfl⟩ := U.pool.exists_word I
  obtain ⟨g,f,hg,hf,_,e⟩ := (v.hall_valid u).axis_word u l.toSync (w := w) j hx hi
  have zero : (V.r.beam i).cost f = 0 := (v.per hf hg i).trans (ite_eq_right hij)
  have clr := (V.r.beam i).clear_iff.mpr zero
  rw [← e]
  refine ((v.family.fit i).height (w := v.hall.relabel w) clr.rat).trans ?_
  exact (congrArg (· * _) clr.ht).trans (zero_mul _)

theorem colors_valid : (v.colors a).Valid where
  play i := (v.family.fit i).play
  regular i := (v.family.fit i).regular
  carries i := (v.family.warm i).carries
  rat := v.family.rat
  total := v.family.total
  axis i j x hx := by
    split
    · subst j
      refine Eq.trans ?_ (l.law.axis_height i hx)
      refine Eq.trans ?_ (v.family.total (l.law.axis_rat i hx)).symm
      exact (Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
        (fun _ _ h => v.other u l h hx)).symm
    · exact v.other u l ‹_› hx

end OAI.NumberTheory.Langlands.HeckeLFunctions.Studio.Venue.Valid
