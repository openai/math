/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Spectral.Fee.Exposure

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Arena.Loss

open NSA Growth

variable {g G : Scale} {A : Arena G} {V : A.Obj} {S : Set V.Aut}
  {M : Loss V} {I : NSA.Obj.{0}} [G.Small I]

set_option synthInstance.maxSize 4096

lemma picked {J : NSA.Obj.{0}} [G.Small J] {f : I → J → Loss V}
    (m : ∀ i j, Mute S (f i j)) (k : I → J)
    (lf : Legal f := by legal) (lk : Legal k := by legal) :
    Exposed g S (rsum fun i => f i (k i)) (rsum fun i => rsum (f i)) := by
  classical
  refine Part.exposed ⟨Mute.rsum fun i => m i _, rsum fun i =>
      rsum fun j => if k i = j then 0 else f i j,
    Mute.rsum fun i => Mute.rsum fun j => ?_, ?_⟩
  · split
    · exact mute_zero
    · exact m i j
  rw [← rsum_add (by legal) (by legal)]
  congr 1
  exact funext fun i => split_rsum (by legal) (k i)

/-- A muted item exposes the sum made from repeating it a moderate number of times. -/
theorem repeat_exposed (m : Mute S M) [g.Small I] :
    Exposed g S (rsum fun _ : I => M) M := by
  have e : Loss.rsum (fun _ : I => M) = (G.res (hcard I)) • M := by
    ext X
    rw [rsum_apply (by legal),Scale.sum_const (c:=M X),smul_apply]
    have c : 0 ≤ (hcard I : ℝˢ) := by standardize; positivity
    rw [max_eq_left (by rtrop [G.small_mod I])]
  rw [e]
  exact m.from_scale (by rtrop [g.small_mod I,G.small_mod I])

end OAI.NumberTheory.RankCircuits.Arena.Loss
