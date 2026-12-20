/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Spectral.Pocket
public import OAI.NumberTheory.RankCircuits.Spectral.Fee.Carry

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Arena.Loss

open NSA Growth
set_option synthInstance.maxSize 4096
variable {G g : Scale} {A : Arena G} {V : A.Obj}
  {S : Set V.Aut} {L : Loss V}
  {X Y : V.Pt}

lemma Rise.close (r : Rise g S X Y) (x : X.Fits g) : X.Near g Y :=
  let ⟨_,m,b⟩ := x; r.near b m

lemma Responsive.up (h : Responsive g S L X) (x : X.Fits g)
    (r : Rise g S X Y) : Responsive g S L Y :=
  h.transfer (r.close x) (fun _ q => h.rise (r.trans q))

open Pt IPred

private lemma near_step (D : V.Pt) {U : V.Pt}
    (l : X ≤ D) (r : D ≤ Y) (a : X.Near g Y)
    (z : X.Near g U) :
    X.Near g (D ⊔ U) := by
  have h := X.d_inf Y D
  rw [inf_eq_left.mpr l,inf_eq_right.mpr r] at h
  have k := X.d_sup U D
  rw [sup_eq_right.mpr l,sup_comm U] at k
  rtrop [X.d_triangle D (D ⊔ U), X.d_nonneg (D ⊔ U)]

lemma Responsive.core_le [A.BoxCompact] {I : NSA.Obj.{0}}
    [g.Small I] [G.Small I] [Nonempty I] (h : Responsive g S L X)
    (hg : g ≤ G) (x : X.Fits g)
    {p : I → V.Pt} (lp : Legal p) (r : ∀ i, Rise g S X (p i)) :
    L (core p) ≤ₐ[g.v] L X := by
  obtain ⟨b⟩ := ‹Nonempty I›
  have t := ipred_le_sum_thru hg (fun s => L (pocket p b s)) (fun _ => 0)
    (fun s i _ => by
      rw [pocket_plus lp]
      let D := pocket p b s
      have n : X.Near g (D ⊔ p i) := near_step D
        ((pocket_iff lp b s).mpr (fun j _ => (r j).le))
        (pocket_le lp b s b (by simp)) ((r b).close x) ((r i).close x)
      change L (D ⊓ p i) ≤ₐ[g.v] L D + ((0 : G.R):ℝˢ)
      xrtrop only [L.sort D (p i), h.rise (r i), h.le n])
  rw [pocket_full,pocket_empty lp,Scale.sum_const,mul_zero] at t
  rtrop only [t,h.rise (r b)]

end OAI.NumberTheory.RankCircuits.Arena.Loss
