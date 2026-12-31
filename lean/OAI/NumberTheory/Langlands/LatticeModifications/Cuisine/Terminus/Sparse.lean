module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus.Insurance

/-!
# Sparse issue of wage licenses

Within one station satisfying the same local hypotheses as the
transport principle, amount and insurance claims suffice on sparse
samples. One sample per pose per positive charge.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus

open PIT Supply Emission Tide
open scoped Ac

variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K]
variable {I J Z : Type} {x : Lot K I} {y : Lot K J}

open Stereo

variable [GeneralizedBooleanAlgebra Z]
variable {t : Twin} {wide : Qty → Prop}

section

variable {w : Wage x.U x.v.lamp Z}
variable (X : Bank x t w.recipe wide) (W : Circulates x t wide w)
include X W

theorem pays_of_sparse (r : Wage.Rates Z)
    (samples : ∀ q b, w.pose q b → ∀ c : ℝ, 0 < c →
      ∃ a y d, Ship x q a y d c ∧ w.Amount r q b a c) :
    w.Pays x.hedge.st r := by
  let := X.ci
  refine (awarded_normalized X W).mp ?_
  intro q b p
  have h := W.wide p
  have s : Steady x t q (w.cut q b) := W.steady p
  have cur : Currencies X.toGeo (normalized X.toGeo r) r q b :=
    currencies_normalized (X.white h)
  constructor
  · intro z
    refine (X.regular z h (steady_top _ _ _) (steady_bot _ _ _)).formula X.toGeo ?_
    intro _ c pos
    obtain ⟨_,_,_,v,m⟩ := samples _ _ p c pos
    refine ⟨_,_,_,v, ?_⟩
    rw [tally_top X.av m.revenue, X.worth.price v, mul_assoc, cur.bare]

  · refine (X.regular_mark h s).formula X.toGeo ?_
    intro _ c pos
    obtain ⟨_,_,_,v,m⟩ := samples _ _ p c pos
    refine ⟨_,_,_,v, ?_⟩
    rw [X.worth.price v, mul_assoc, cur.cut]
    exact m.cut
  · intro z
    refine (X.regular z h s (steady_bot _ _ _)).formula X.toGeo ?_
    intro _ c pos
    obtain ⟨_,_,_,v,m⟩ := samples _ _ p c pos
    refine ⟨_,_,_,v, ?_⟩
    rw [tally_wage X.av m.revenue, m.earn, X.worth.price v, mul_assoc, cur.earn]

end

variable {r : Recipe x.U x.v.lamp Z}
variable (X : Bank x t r wide)
include X

theorem insured_of_sparse (Ω : Z) {q : Qty} (h : wide q) {S T : Mark x}
    (s : Steady x t q S) (u : Steady x t q T)
    (samples : ∀ c : ℝ, 0 < c →
      ∃ a y d, Ship x q a y d c ∧ portion x r Ω q S a ≤ portion x r Ω q T a) :
    Insured x r Ω q S T := by
  refine (insured_iff_tracks X Ω h).mpr ?_
  refine (X.regular Ω h s u).formula X.toGeo ?_
  intro _ c pos
  obtain ⟨_,_,_,v,l⟩ := samples c pos
  refine ⟨_,_,_,v, ?_⟩
  rw [X.tally_eq Ω h _ _ v, mul_zero, gap_eq_zero]
  exact l


theorem coverage_of_sparse (R : Z → Qty → ℚ → ℚ → Prop)
    {a b : Wage x.U x.v.lamp Z} (s : Circulates x t wide a) (u : Circulates x t wide b)
    (samples : ∀ Ω q p p', a.pose q p → b.pose q p' → R Ω q p p' → ∀ c : ℝ, 0 < c →
      ∃ m y d, Ship x q m y d c ∧
        portion x r Ω q (a.cut q p) m ≤ portion x r Ω q (b.cut q p') m) :
    Coverage x r a b R := by
  intro Ω q p p' v w h m y d c t
  exact insured_of_sparse X Ω (s.wide v) (s.steady v) (u.steady w)
    (samples _ _ _ _ v w h) t

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus

open PIT Supply Emission Tide
open scoped Ac

variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K]
variable {I J Z : Type} {x : Lot K I} {y : Lot K J}


theorem Regular.equal (X : Geo x) {q : Qty} {f : Batch x.M.N → ℝ}
    (r : Regular x q f)
    {a w d c b w' d'} (s : Ship x q a w d c) (t : Ship x q b w' d' c) :
    f a = f b := by
  by_cases p : 0 < c
  · exact r.same s t p
  · have h := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp p) (X.pos s.white).le
    exact (r.small (le_antisymm ((X.worth.price s).le.trans h) ((len _).nonneg _))).trans
      (r.small (le_antisymm ((X.worth.price t).le.trans h) ((len _).nonneg _))).symm

variable [GeneralizedBooleanAlgebra Z] {t : Stereo.Twin} {wide : Qty → Prop}
variable {w : Wage x.U x.v.lamp Z}
variable (X : Bank x t w.recipe wide) (W : Circulates x t wide w)
variable {q : Qty} {b : ℚ}
include X W

open scoped Wage

theorem Bank.full (p : w.pose q b) {a u d c} (s : Ship x q a u d c) :
    w.Full q a := by
  let := X.ci
  obtain ⟨_,g,_⟩ := X.live
  exact ⟨_, w.recipe.total_assembly X.av (g.earns (W.wide p) s)⟩


theorem Bank.uniform (Ω : Z) (p : w.pose q b) {a u d c a' u' d'}
    (s : Ship x q a u d c) (s' : Ship x q a' u' d' c) :
    len _ (w.earns Ω q b a) = len _ (w.earns Ω q b a') := by
  let := X.ci
  rw [← (X.full W p s).difference_value, ← (X.full W p s').difference_value]
  exact (X.regular Ω (W.wide p) (W.steady p) (steady_bot _ _ _)).equal X.toGeo s s'

theorem Bank.uniform_share (Ω : Z) (p : w.pose q b) {a u d c a' u' d'}
    (s : Ship x q a u d c) (s' : Ship x q a' u' d' c) :
    rk (w.share Ω q b a) = rk (w.share Ω q b a') := by
  let := X.ci
  rw [← (X.full W p s).earned_length, ← (X.full W p s').earned_length]
  exact X.uniform W Ω p s s'

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus
