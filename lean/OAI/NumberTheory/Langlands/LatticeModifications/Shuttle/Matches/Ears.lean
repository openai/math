module
import OAI.NumberTheory.Langlands.DSeries.DSeriesBasic

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches.Basket.Hearken

/-!
# Detecting gone
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches

open CategoryTheory DG

open scoped Ac

open Filter Topology Stem Db

variable {I : Type} {U : UFrame I} {A B : I → Heart}
variable [Db.Law]

variable {e : Test A B}

-- Speed defeq through nested categories.
set_option backward.isDefEq.lazyProjDelta false in
lemma through_stable : (yard U A).triCat.Stable
    (fun X => (harbor U B).Gone (runTest e X)) := by
  refine vol_stable.and ?_
  let s := (harbor U B).series
  apply TriCat.Stable.of_susp
  · exact s.neg_isZero (((zero_iff _).mp (Limits.isZero_zero (yard U A).Obj)).mono
      fun i z => (op (e i)).exact.isZero z)
  · intro _ _ t
    exact s.neg_susp_iff ((susp_year t).mono fun i h => h.map (op (e i)).exact)
  · intro _ _ _ t
    exact s.neg_ext ((ext_year t).mono fun i h => h.map (op (e i)).exact)

variable {J : Type}

structure Detect (U : UFrame I) (e : J → Test A B) (stock : Entries A → Prop) where
  hears : (yard U A).Obj → Prop
  stable : (yard U A).triCat.Stable hears
  sees : ∀ X, stock X → hears (skiff U X)
  gone : ∀ X, (harbor U A).Bulk X → hears X →
    (∀ j, (harbor U B).Gone (runTest (e j) X)) → (harbor U A).Gone X

def Sharp (U : UFrame I) (e : J → Test A B) (stock : Entries A → Prop) : Prop :=
  ∀ (ε : ℝ), 0 < ε → ∀ S : Finset (Entries A), (∀ X ∈ S, stock X) →
    ∃ a : Basket J, a.Valid e U ∧ ∀ X ∈ S, ∀ᶠ i in U.f, a.toll e i (X i) ≤ ε

lemma Sharp.detect {e : J → Test A B} {stock} (p : ∀ j, Paid U (e j))
    (h : Sharp U e stock) : Nonempty (Detect U e stock) := by
  classical
  choose a v k using fun t : Rect stock => h _ (Rect.pos t) _ (Rect.all t)
  have d : Dims U.f atTop (C := (harbor U A).C)
      (fun t i X => (a t).tollD e i X) :=
    .of_forall fun _ => Basket.dim _ p (v _)
  refine ⟨⟨_,d.all_stable,?_,?_⟩⟩
  · intro X x n ε z
    filter_upwards [Rect.fine x z] with t m
    by_cases l : n = 0
    · rw [l, TriCat.shift_zero]
      filter_upwards [k t X m.1,(a t).toll_skiff p X] with i g r
      exact r.le.trans (g.trans m.2)
    · filter_upwards [off_skiff (U := U) X l] with i eq
      exact ((a t).fee_le (fun _ => (price _).r_nonneg ..)).trans (eq.le.trans z.le)
  · intro X b hear tests
    refine listen b (fun n => tendsto_order.mpr ⟨fun _ g => .of_forall fun _ =>
      g.trans_le ((price _).r_nonneg ..), ?_⟩)
    intro ε z
    obtain ⟨t,m⟩ := (hear n (ε/3) (by positivity)).exists
    filter_upwards [m,(a t).restitute
      (fun j => stable_shift through_stable (tests j) n) (half_pos z)] with i l r
    exact r.trans_lt ((add_le_add_left l _).trans_lt (by linarith only [z]))

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches
