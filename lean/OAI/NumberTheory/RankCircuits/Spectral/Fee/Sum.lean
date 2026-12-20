/- Changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Flags.Loss
public import OAI.NumberTheory.RankCircuits.Tally.NSA

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Arena.Loss

open NSA Tally

set_option synthInstance.maxSize 1024

variable {G : Scale} {A : Arena G} {V : A.Obj} {I : NSA.Obj.{0}} [G.Small I]

open Classical in
/-- Small sum. Returns zero on illegal families. -/
def rsum (f : I → Loss V) : Loss V :=
  if h : Legal f then
    { toFun := fun X => Scale.sum (fun i => f i X)
      legal_to := by legal
      penalty := by rich
      convex := by
        intro X Y t p q
        focus_sum; exact fun i => (f i).convex X Y p q
      shift := fun X a => by simp
      sort := fun X Y => by focus_sum; exact fun i => (f i).sort X Y
      nonneg := fun X => by focus_sum; exact fun i => (f i).nonneg X
      zero := by focus_sum; exact fun i => (f i).zero }
  else 0

lemma rsum_apply {f : I → Loss V} (h : Legal f) (X : V.Pt) :
    rsum f X = Scale.sum (fun i => f i X) := by
  rw [rsum,dite_eq_left h]

@[legal] lemma legal_rsum : Legal (@rsum _ A) := by
  legal_intro P v hv J hJ s _hs f hf
  have e : (fun p => ⇑(rsum (f p))) = fun p X => Scale.sum (fun i => f p i X) :=
    funext fun p => funext (rsum_apply (hf.legal p))
  apply plot
  · rw [e]; rich
  · intro K u x hx
    simp only [congrFun e]
    rich

lemma rsum_zero : rsum (fun _ : I => (0 : Loss V)) = 0 := by
  ext
  rw [rsum_apply (by legal),zero_apply]
  focus_sum; exact fun _ => rfl

lemma rsum_add {f g : I → Loss V} (hf : Legal f) (hg : Legal g) :
    rsum (fun i => f i + g i) = rsum f + rsum g := by
  ext X
  rw [rsum_apply (by legal), add_apply, rsum_apply hf,rsum_apply hg]
  focus_sum; exact fun _ => rfl

lemma rsum_smul {f : I → Loss V} (hf : Legal f) (s : G.R) :
    rsum (fun i => s • f i) = s • rsum f := by
  ext X
  rw [rsum_apply (by legal), smul_apply,rsum_apply hf]
  focus_sum; exact fun _ => rfl

open Classical in
lemma rsum_spike (i : I) (L : Loss V) :
    rsum (fun j => if i = j then L else 0) = L := by
  ext X
  rw [rsum_apply (by legal)]
  convert Scale.sum_spike i (L X) using 1
  congr 1
  funext j; split <;> rfl

end OAI.NumberTheory.RankCircuits.Arena.Loss
