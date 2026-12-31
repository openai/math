module
import OAI.NumberTheory.Langlands.DSeries.DSeriesBasic

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches.Annual
public import OAI.NumberTheory.Langlands.TriCat.StableOrth

/-!
# Volume tests
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches

open CategoryTheory DG

open scoped Ac

open Filter Topology Stem Db

variable {I : Type} {U : UFrame I} {A B : I → Heart}
variable [Db.Law]

open Limits

variable {e : Test A B}

def Vol (e : Test A B) (X : (yard U A).Obj) :=
  (harbor U B).Bulk (runTest e X)

def Fed (U : UFrame I) (e : Test A B) (X : Entries A) :=
  ∃ M, ∀ᶠ i in U.f, len _ (e i (X i)) ≤ M

-- Speed defeq through nested categories.
set_option backward.isDefEq.lazyProjDelta false in
lemma vol_stable : (yard U A).triCat.Stable (Vol e) := by
  let s := (harbor U B).series
  apply TriCat.Stable.of_susp
  · exact s.bulk_isZero (((zero_iff _).mp (isZero_zero (yard U A).Obj)).mono
      fun i z => (op (e i)).exact.isZero z)
  · intro _ _ t
    exact s.bulk_susp_iff ((susp_year t).mono fun i h => h.map (op (e i)).exact)
  · intro _ _ _ t
    exact s.bulk_ext ((ext_year t).mono fun i h => h.map (op (e i)).exact)

lemma Paid.vol (p : Paid U e) {X} (x : (harbor U A).Bulk X) :
    Vol e X :=
  (follows_runTest.pays p).bulk x

lemma Fed.vol (p : Paid U e) {X} (x : Fed U e X) :
    Vol e (skiff U X) := by
  obtain ⟨M,m⟩ := x
  refine ⟨⟨base,base+1,?_⟩,M,?_⟩
  · filter_upwards [p.exact] with i a
    exact (mark a).t.band (lands _ _)
  · filter_upwards [p.exact,m] with i a b
    exact ((mark a).up_mass _).le.trans b

lemma fed (p : Paid U e) {X} (x : Vol (U := U) e X) {Y : Entries A}
    (r : ∀ i, Rep (Y i) (X i)) : Fed U e Y := by
  obtain ⟨_,M,m⟩ := x
  refine ⟨M, ?_⟩
  filter_upwards [p.exact,m] with i a b
  exact (rep_len ((mark a).rep (r i))).le.trans
    (((price _).r_le_mass _ _).trans b)

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches
