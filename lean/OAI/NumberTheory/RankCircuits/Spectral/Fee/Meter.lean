/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Spectral.Fee.Meet
public import OAI.NumberTheory.RankCircuits.XTrop.Residue

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena.Loss

open NSA Growth
set_option synthInstance.maxSize 4096
variable {G g : Scale} {A : Arena G} {V : A.Obj}
  {S : Set V.Aut}
  {X : V.Pt}

open IPred
variable {I : NSA.Obj.{0}} [G.Small I]

/-- Budget for loss families. The meter records a legal score for every subset.
At singleton this sees actual loss. Progress per unit width dominates
forecast at a nearby responsive point. -/
structure Meter (g : Scale) (S : Set V.Aut) (X : V.Pt)
    (F : I → Loss V) (w : I → G.R) (D : G.R) where
  le : g ≤ G
  positive : ∀ i, 0 < w i
  legal_w : Legal w
  size : g.Mod (Scale.sum w).val
  score : IPred I → G.R
  legal_score : Legal score
  zero : score emptyP = 0
  one (i) : score (IPred.plus i emptyP) = w i * F i X
  bound (s) : score s ≤ₐ[g.v] D
  step (s i) : i ∉ s → ∀ Y, Y.Near g X → Responsive g S (F i) Y →
    F i Y ≤ₐ[g.v] ((score (IPred.plus i s) - score s) / w i : G.R)

variable {F : I → Loss V} {width : I → G.R} {D : G.R}

theorem Meter.lower (m : Meter g S X F width D) (lF : Legal F)
    (play : ∀ i, Responsive g S (F i) X) :
    Scale.sum (fun i => width i * F i X) ≤ₐ[g.v] D := by
  suffices h : Scale.sum (fun i => width i * F i X) ≤ₐ[g.v] m.score fullP by
    rtrop only [h,m.bound fullP]
  have lw := m.legal_w
  have ls := m.legal_score
  let gap := Scale.sum (fun i => width i * F i X) - m.score fullP
  by_contra k
  have gp : 0 < gap := by rtrop +zetaDelta only [k,m.le]
  have gm : g.Mod gap.val⁻¹ := by xrtrop +zetaDelta only [k,m.le]
  have tp : 0 < Scale.sum width + 1 :=
    add_pos_of_nonneg_of_pos (Scale.sum_nonneg lw (fun i => (m.positive i).le)) zero_lt_one
  let ε := gap / (Scale.sum width + 1)
  have ep : 0 < ε := div_pos gp tp
  have em : g.Mod ε.val⁻¹ := by unfold ε; rtrop only [gm,gp,m.size,tp,m.le]
  have t := ipred_ge_sum m.score (fun i => width i * F i X - ε * width i)
    (fun s i hi => by
      rw [mul_comm ε, ← mul_sub, ← le_sub_iff_add_le',mul_comm, ← le_div_iff₀ (m.positive i)]
      xrtrop only [ep,em,m.le,m.step s i hi X (.refl X) (play i)])
  rw [Scale.sum_sub (by legal) (by legal), Scale.sum_mul ε lw,m.zero] at t
  have e : ε * (Scale.sum width + 1) = gap := div_mul_cancel₀ _ tp.ne'
  unfold gap at e
  linarith only [t,e,ep]

end OAI.NumberTheory.RankCircuits.Arena.Loss
