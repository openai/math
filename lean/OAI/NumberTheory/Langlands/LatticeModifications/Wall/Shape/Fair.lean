module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Leave
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Traffic
public import OAI.NumberTheory.Langlands.LatticeModifications.OrbitsLow
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Showroom
public import OAI.NumberTheory.Langlands.AG.GD.Stable

/-!
Orbit size on Trim.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape
variable {R : Roster} (S : Shape R) {m l : ℕ∞} {A : R.Alg}

variable {m : ℕ}
set_option backward.isDefEq.respectTransparency.types false in
lemma trim_cost [SceneAPI R.k] [ChartDimAPI R.k] (c : PerfectQP (S.trim m))
    {z : Set (S.trim m).Pt} (hz : IsClosed z) (s : (S.street m).Stable z)
    (x : (S.trim m).BasePts) (hx : ratPt x ∈ z) :
    ∑ i, uAtlas.orbitSize (S.room m i) ((S.city m).app x i) ⊥ ≤ dimSet z := by
  let u : pt R.k ⟶ S.auxiliary := (ptIso _).hom ≫ ofPoint x.val.1.2
  rw [← finsum_eq_sum_of_fintype]
  refine Showroom.show_cost c (S.markCity_city m u) hz
    (fun i => uAtlas.neighbors (S.room m i) ((S.city m).app x i)) ?_ ?_
  · intro i
    let t := (S.city m).app x i
    let r := R.turn (S.throttle m)
    exact ⟨t, _, _, (S.turnAct m i).act_id _ _ (r.src_id _)⟩
  · intro y hy
    change ∀ i, ∃ j e, (S.turnAct m i).act j (x.val.1.1 i) e = (y i).val.1 at hy
    choose j e w using hy
    let x' := (S.markCity m u).app y
    let a : (S.traffic m).arr.BasePts := ⟨(j,x.val.1),funext e⟩
    have o : (S.traffic m).tgt.app a = x'.val.1 := by
      refine Prod.ext (funext w) ?_
      change x.val.1.2 = u.app _
      simp [u]
    let b : (S.street m).arr.BasePts := ⟨x,x',a,rfl,o⟩
    have r := s (ratPt b)
    rw [ptMap_ratPt, ptMap_ratPt] at r
    exact r.mp hx

def wellVisited (m : ℕ) : Prop :=
  ∀ i, uAtlas.Low R.p R.k R.σ (S.profile i).word m

open Filter

lemma wellVisited_eventually [OrbitLow R.p R.k R.n R.E] :
    ∀ᶠ m in atTop, S.wellVisited m := by
  unfold wellVisited
  exact eventually_all.mpr fun _ => eventually_atTop.mpr (OrbitLow.eventually ..)

variable [SceneAPI R.k] [ChartDimAPI R.k] (L : S.wellVisited m)
variable (c : PerfectQP (S.trim m))
variable {z : Set (S.trim m).Pt} (hz : IsClosed z) (s : (S.street m).Stable z)
variable (x : (S.trim m).BasePts) (hx : ratPt x ∈ z)
include L c hz s hx

lemma ticket_lower : (R.jetDimens m : WithBot ℕ∞) ≤ dimSet z := by
  refine le_trans ?_ (S.trim_cost c hz s x hx)
  rw [Roster.jetDimens, Nat.cast_sum]
  exact Finset.sum_le_sum fun i _ => (L i).bound ..

lemma ticket_gap (h : dimSet z ≤ ((R.jetDimens m + 1 : ℕ) : WithBot ℕ∞)) (i : R.I) :
    ratPt (x.val.1.1 i) ∈ uAtlas.basic R.p R.k R.σ (S.profile i).word m := by
  by_contra hn
  have t := (S.trim_cost c hz s x hx).trans h
  classical
  let f (j : R.I) : ℕ := jetDim R.n R.E m + (if j = i then R.n else 0)
  have e : ∑ j, f j = R.jetDimens m + R.n := by
    simp [f, Finset.sum_add_distrib, Roster.jetDimens]
  have n := (L i).large (S.neutral i) (S.room m i) ((S.city m).app x i) ⊥ hn
  have bad : ∑ j, f j ≤ R.jetDimens m + 1 := by
    rw [← Nat.cast_le (α:=WithBot ℕ∞), Nat.cast_sum]
    refine le_trans (Finset.sum_le_sum ?_) t
    intro j _
    by_cases a : j = i
    · subst j; simp only [f, Nat.cast_add]
      exact (L i).gap (S.neutral i) _ _ _ hn
    · simp only [f, ite_eq_right a, add_zero]
      exact (L j).bound ..
  omega

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
