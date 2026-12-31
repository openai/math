module

public import OAI.NumberTheory.Langlands.Fr.FramedAPI
public import OAI.NumberTheory.Langlands.Digit.ShellAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.PlayedAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Period.PPower
import OAI.NumberTheory.Langlands.Fr.Shell
import OAI.NumberTheory.Langlands.Digit.Geometry.RayGeometry
import OAI.NumberTheory.Langlands.Fr.FramedBasic

/-!
# Distance for ordered paths
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Fr

open Digit LatticeModifications.Period

variable {p : ℕ} [Fact p.Prime] [API p] [ShellAPI]
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {g b : GL ι ℚ_[p]} {M N : ℝ → Fr p ι} {t : ℝ}

lemma SubTo.dSq (h : SubTo t M N)
    (m : Bounds g b M t) (n : Bounds g b N t) (ht : 0 ≤ t) :
    (physical p (Rel g b)).dSq (path g b M t) (path g b N t)
      = t^2 * (rate g M - rate g N) := by
  have e := (path_ray m).overlap (path_ray n) ht le_rfl le_rfl
  have en := (path_ray n).overlap (path_ray n) ht le_rfl le_rfl
  have ei : (∫ s in 0..t, (physical p (Rel g b)).cost (path g b M s ⊔ path g b N s)) =
      ∫ s in 0..t, (physical p (Rel g b)).cost (path g b N s ⊔ path g b N s) := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le ht]
    intro s hs
    dsimp only
    rw [sup_idem]
    have w := (h.mono hs.2).path_gap (m.mono hs.2) (n.mono hs.2) hs.1
    have a := (m.mono hs.2).path_valid hs.1
    have b := (n.mono hs.2).path_valid hs.1
    have c := (physical ..).valid_sup a b
    rw [← sub_eq_zero, (physical ..).cost_sub c b, (physical ..).gap_sup a b,
      (physical ..).gap_of_le b c le_sup_right, w, sub_self]
  rw [ei, sub_self, zero_mul] at e
  rw [(physical ..).dSq_self (n.path_valid ht), sub_self, zero_mul] at en
  linarith

end OAI.NumberTheory.Langlands.Fr

namespace OAI.NumberTheory.Langlands.LatticeModifications

open EN Lab ArithmeticIntersections.Meters Period Digit

variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : Nat.Primes}
    {G : Geo finiteKit} {P : PhysicalModel p G} {w t : ℝ}
    [Fr.API p.val] [ShellAPI]

lemma Player.point_dist (k : Player P w) (E : Traj.Env p ι)
    {M N : ℝ → Fr p.val ι} (h : Fr.SubTo t M N)
    (m : Fr.Bounds E.g E.b M t) (n : Fr.Bounds E.g E.b N t) (ht : 0 ≤ t) :
    dist (E.point P M t) (E.point P N t) ^ 2
      = w * (t^2 * (Fr.rate E.g M - Fr.rate E.g N)) := by
  have : PPower p E.lab := inferInstanceAs (PPower p.val (Rel E.g E.b))
  rw [← h.dSq m n ht]
  exact (k.model.laws E.lab).dSq (m.path_valid ht) (n.path_valid ht)

end OAI.NumberTheory.Langlands.LatticeModifications
