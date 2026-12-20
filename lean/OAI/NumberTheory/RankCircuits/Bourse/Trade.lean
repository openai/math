module
-- OAI.NumberTheory.EllipticRank changes: sparse contracts.
public import OAI.NumberTheory.RankCircuits.Bourse.Roll
public import OAI.NumberTheory.RankCircuits.Mac.Contracts

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
set_option synthInstance.maxSize 4096

namespace Bourse
open NSA Growth ScaleSeq Igneous Square Harp Leaf Hearth Ramp Tunnel Arena.Pt
open scoped Rack
open Cipher
variable
  {z : Archive} [z.Ukulele] [z.RichHarp] [z.Printer] [z.PrinterOK] [z.Weld]
set_option linter.unusedSectionVars false

variable {X Y Z : z.Z.Pt} {f g : Fuel} {p q r : Permit} {k l w : ℝˢ}

theorem equity (x : z.Node p X) (fr : p.Fresh f) (sw : f.Swing g)
    (y : z.Fired q (.burn f k) Y) (s : z.Fired r (.burn g l) Z)
    (wt : w = 1 ∨ w = 0 ∧ ∀ i t u, f.Has i t → g.Has i u → u ≤ t) :
    f.debit z.E + w * g.debit z.E + ((f.sigma g)^2 - (f.sigma g)^2/U^65 - 2)
      ≤ₐ[Q 499] (risk w X Y Z).val := by
  have wt' (i t u) (a : f.Has i t) (b : g.Has i u) : w = 1 ∨ w = 0 ∧ u ≤ t :=
    wt.imp_right (fun h => ⟨h.1,h.2 i t u a b⟩)
  induction f, g, sw using Fuel.swing_cases with
  | one a t u sw =>
    rw [Fuel.debit_one,Fuel.debit_one,Fuel.sigma_one,sq_abs]
    simp at fr
    rw [Fuel.swing_one,Fuel.ok_one,Fuel.ok_one] at sw
    have e := earn x fr sw.1 sw.2.1 sw.2.2 (wt' a t u (by simp) (by simp))
      (reserve_fired y (by simp)) (reserve_fired s (by simp))
    xtrop only [e] unfold [payout]
  | pair a t u b v h sw =>
    rw [Fuel.debit_pair,Fuel.debit_pair,Fuel.sigma_pair]
    simp at fr
    rw [Fuel.swing_pair,Fuel.ok_pair,Fuel.ok_pair] at sw
    obtain ⟨⟨ne,T,V⟩,⟨_,U',H⟩,i,j⟩ := sw
    obtain ⟨_,m⟩ := roll a t u Y
    obtain ⟨_,n⟩ := roll a u t Z
    have d := paid x fr.1 T U' i (wt' a t u (by simp) (by simp))
      (reserve_fired y (by simp)) (reserve_fired s (by simp)) m n
    have e := earn x fr.2 V H j (wt' b v h (by simp) (by simp))
      (m.reserve (reserve_fired y (by simp)) ne)
      (n.reserve (reserve_fired s (by simp)) ne)
    rw [show hsqrt ((t-u)^2 + (v-h)^2)^2 = (t-u)^2 + (v-h)^2 by xtrop only]
    xtrop only [d,e] unfold [payout]

private theorem cover_risk {d e σ w : ℝˢ} {R : topS.R}
    (h : d + w*e + (σ^2 - σ^2/U^65 - 2) ≤ₐ[Q 499] R.val)
    (mw : topS.Mod w) (md : topS.Mod d) (me : topS.Mod e) (ms : topS.Mod σ) :
    topS.res d + topS.res w * topS.res e + ((topS.res σ)^2 -
      (topS.res σ)^2 / topS.res (U^60) - 4) ≤ R := by
  have c : σ^2/U^65 ≤ σ^2/U^60 := by xtrop only
  have a : (topS.res w * topS.res e).val =ₐ[topS.v] w * e := by xrtrop only [mw,me]
  have b : ((topS.res σ)^2).val =ₐ[topS.v] σ^2 := by xrtrop only [ms]
  have f : ((topS.res σ)^2 / topS.res (U^60)).val =ₐ[topS.v] σ^2 / U^60 := by
    xrtrop only [ms,b]
  rtrop

variable (z) in
theorem _root_.OAI.NumberTheory.RankCircuits.Archive.trade : z.harp.Trade z.seed := by
  intro p X x f g fr sw q Y k y r Z l s v wt
  obtain ⟨w,t,rfl⟩ : ∃ w : ℝˢ, (w = 1 ∨
      w = 0 ∧ ∀ i t u, f.Has i t → g.Has i u → u ≤ t) ∧ topS.res w = v := by
    rcases wt with rfl | ⟨rfl,h⟩
    · exact ⟨1,.inl rfl,by rtrop⟩
    exact ⟨0,.inr ⟨rfl,h⟩,by rtrop⟩
  have h := cover_risk (equity (z:=z) x fr sw y s t) (by rtrop only [t])
    (by rtrop only [f.debit_nominal z.E sw.left]) (by rtrop only [g.debit_nominal z.E sw.right])
    (by rtrop only [sw.sigma_bound,f.sigma_nonneg g])
  unfold risk at h
  unfold Instrument.debt
  linear_combination h

end Bourse
end OAI.NumberTheory.RankCircuits
