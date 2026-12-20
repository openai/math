/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Spar.Tack
public import OAI.NumberTheory.RankCircuits.Torque.Shade.Quota

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
set_option synthInstance.maxSize 4096

namespace Ink


def pull (b : ℝ) (p : Nat.Primes) (x : ℝ) (k : ℤ) :=
  ⌊x*b⌋ + (k-⌊x*b⌋) % (p.val : ℤ)

lemma pull_add (b : ℝ) (p : Nat.Primes) (x : ℝ) (k : ℤ) :
    pull b p x (k+p.val) = pull b p x k := by
  unfold pull; rw [add_sub_right_comm,Int.add_emod_right]

lemma pull_bound (b : ℝ) (p : Nat.Primes) (x : ℝ) (k : ℤ) :
    (p.val : ℤ) ∣ pull b p x k - k ∧
    |(pull b p x k : ℝ) - x*b| ≤ p.val := by
  let j := ⌊x*b⌋
  refine ⟨⟨-((k-j)/p.val),?_⟩,?_⟩
  · unfold pull
    linear_combination Int.emod_add_mul_ediv (k-j) p.val
  have g : 0 < (p.val : ℤ) := by exact_mod_cast p.property.pos
  have n := Int.emod_nonneg (k-j) g.ne'
  have m := Int.emod_lt_of_pos (k-j) g
  unfold pull
  push_cast
  cash [Int.floor_le (x*b),Int.lt_floor_add_one (x*b)]

@[internal] def spool {S : NSA.Obj.{0}} (k : Shift S) (w : Paint S) (p : HPrime) : Shift S :=
  ★[b := shearBase](fun i => pull b p (w i) (k i))


variable [PlaceAPI] {z : Archive}
  {s : Slot} {F : Cab z} {q : HParam} {k l : Steps z} {x y w : Paint z.Spect}


variable {p : HPrime}
section
omit [PlaceAPI]

lemma spool_per {S : NSA.Obj.{0}} {m} {D : Rotor S m} {w : Paint S}
    (f : hpFree D.strip w) (p) : D.Periodic p (spool D.k w p) := by
  standardize with f
  intro i
  exact ⟨_, pull_add _ _ (w i), fun j => congrArg (pull _ p · _) (f i j)⟩

lemma spool_bound (k : Steps z) (w) (p : HPrime) (i : z.Spect) :
    (p.nat : ℤˢ) ∣ spool k w p i - k i ∧
    |(spool k w p i : ℝˢ) - w i*shearBase| ≤ p.num := by
  standardize; exact pull_bound ..

def Agree (s : Slot) (k : Steps z) (x w : Paint z.Spect) :=
  ∀ i, (k i : ℝˢ)/shearBase + x i - w i ≺ hsqrt s.a

lemma Agree.turn (h : Agree s k x w) (j : Shot z s p) (i : z.Spect) :
    ((spool k w p i : ℝˢ) - k i)/shearBase - x i ≺ hsqrt s.a := by
  have o : ((spool k w p i : ℝˢ) - w i*shearBase)/shearBase ≺ hsqrt s.a := by
    trop only [j.ready.good,j.large,(spool_bound k w p i).2]
  rw [show ((spool k w p i : ℝˢ) - k i)/shearBase - x i =
    ((spool k w p i : ℝˢ) - w i*shearBase)/shearBase -
    ((k i : ℝˢ)/shearBase + x i - w i) from by cash [show shearBase > 0 from by xtrop]]
  xtrop -triggers only [h i,o]

end


lemma Agree.rig (h : Agree s k x w) (j : Shot z s p)
    (a : Rig F s k) (b : Breeze F s x) (f : hpFree F.air.home w) :
    Rig F s (spool k w p-k) := by
  refine ⟨a.good,fun i => ?_,?_⟩
  · rw [Arr.sub_apply,phase]; push_cast
    xtrop only [b.good,b.small i,h.turn j i]
  · have g := a.free
    standardize with f g
    intro i t
    simp only [Pi.sub_apply, f _ _, g _ _]
