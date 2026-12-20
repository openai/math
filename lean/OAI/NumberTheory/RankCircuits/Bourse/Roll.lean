module
-- OAI.NumberTheory.EllipticRank changes: sparse contracts.
public import OAI.NumberTheory.RankCircuits.Bourse.Reserve

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
set_option synthInstance.maxSize 4096

namespace Bourse
open NSA Growth ScaleSeq Igneous Square Harp Leaf Hearth Ramp Tunnel Arena.Pt
open scoped Rack
open Cipher

variable (E : EC.Env) (r : Row) {t u : ℝˢ}

private theorem telescope (n : ℕˢ) (mn : (n : ℝˢ) ≼ₐ[Q 499] 1)
    (v : ℕˢ → topS.R) (f : ℕˢ ⟶ᵢ ℝˢ)
    (step : ∀ j < n, (v j).val ≤ₐ[Q 499] (v (j+1)).val - f j * bitMass E)
    (lv : Legal v := by legal) :
    (v 0).val ≤ₐ[Q 499] (v n).val - digits E n (fun j => f j) := by
  obtain ⟨w,h⟩ := lv.approxNat (n:=n) (by trop)
  by_cases e : n = 0
  · subst n
    rw [show digits E 0 (fun j => f j) = 0 by standardize; simp]
    trop
  have m : ∃ j < n, w 0 - (w n - digits E n (fun j => f j)) ≤
      n * (w j - (w (j+1) - f j * bitMass E)) := by
    standardize with e
    obtain ⟨j,hj,k⟩ := Finset.exists_max_image (Finset.range n)
      (fun i => w i - w (i+1) + f i * ((2 : ℕ) * Real.log E.ℓ)) (Finset.nonempty_range_iff.mpr e)
    refine ⟨j,Finset.mem_range.mp hj,?_⟩
    have g (x y z : ℝ) : x - (y-z) = x-y+z := by ring
    rw [g,← Finset.sum_range_sub',← Finset.sum_add_distrib,g]
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using Finset.sum_le_sum k
  obtain ⟨j,hj,z⟩ := m
  xrtrop +cash [h 0 (by standardize; omega),h n le_rfl,h j hj.le,
    h (j+1) (by standardize with hj; omega),step j hj]

theorem ticket_anti (le : u ≤ t) (j) :
    ticket E r t j ≤ ticket E r u j :=
  due_mono E (by trop [maskP_shift E r t u]) j

private def slice (t u : ℝˢ) :=
  digits E (heightN E (rowLevel r))
    (fun j => rise (ticket E r t j) (ticket E r u j) ^ 2)

private theorem slice_swap (t u : ℝˢ) : slice E r t u = slice E r u t := by
  unfold slice; congr 1
  funext j; rw [rise,rise,min_comm (ticket ..),abs_sub_comm]

private theorem slice_gain (ht : |t| ≤ clockCap) (le : u ≤ t) (swing : t-u ≤ 4*T) :
    (t-u)^2 - (t-u)^2 / U^65 - 1 ≤ slice E r t u := by
  refine (mask_draw E r ht _ (by trop) swing).trans_eq ?_
  rw [sub_sub_cancel,slice,draw]
  congr 1; funext j
  xtrop [ticket_anti E r le j] unfold [ticket,rise,lever]

private theorem slice_good (ht : |t| ≤ clockCap) (hu : |u| ≤ clockCap) (swing : |t-u| ≤ 4*T) :
    (t-u)^2 - (t-u)^2 / U^65 - 1 ≤ slice E r t u := by
  rcases le_total u t with h|h
  · exact slice_gain E r ht h (by trop)
  rw [slice_swap,sub_sq_comm]
  exact slice_gain E r hu h (by trop)

/-- Per-row lower payoff. -/
def payout (w t u : ℝˢ) :=
  demand E r t + w * demand E r u + ((t-u)^2 - (t-u)^2 / U^65 - 1)

@[internal] def bonus (w t u : ℝˢ) : ℕˢ ⟶ᵢ ℝˢ :=
  opack (fun j => reward w (ticket E r t j) (ticket E r u j))

private theorem payout_le (ht : |t| ≤ clockCap) (hu : |u| ≤ clockCap) (swing : |t-u| ≤ 4*T)
    (w : ℝˢ) :
    payout E r w t u ≤ digits E (heightN E (rowLevel r)) (fun j => bonus E r w t u j) := by
  unfold payout
  refine (add_le_add le_rfl (slice_good E r ht hu swing)).trans_eq ?_
  unfold slice demand invoice
  standardize
  rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [add_mul,add_mul,mul_assoc w]

variable
  {z : Archive} [z.Ukulele] [z.RichHarp] [z.Printer] [z.PrinterOK] [z.Weld]
set_option linter.unusedSectionVars false

variable {r} {w : ℝˢ} {X Y Z : z.Z.Pt} {p : Permit}

theorem paid (x : z.Node p X) (fr : r ∉ p.rows)
    (ht : |t| ≤ clockCap) (hu : |u| ≤ clockCap) (swing : |t-u| ≤ 4*T)
    (weight : w = 1 ∨ w = 0 ∧ u ≤ t)
    (y : Reserve r t Y) (s : Reserve r u Z)
    {f g} (m : Roll r t u Y f) (n : Roll r u t Z g) :
    (risk w X (f 0) (g 0)).val ≤ₐ[Q 499] (risk w X Y Z).val - payout z.E r w t u := by
  have lf := m.legal
  have lg := n.legal
  have drop := telescope z.E (heightN z.E (rowLevel r)) (by trop)
    (fun j => risk w X (f j) (g j)) (bonus z.E r w t u) (fun j h => by
      have h' : j+1 ≤ heightN z.E (rowLevel r) := by standardize with h; omega
      have w' : r = r → j < j+1 := by intro; standardize; omega
      rw [m.step j h,n.step j h,show bonus z.E r w t u j =
        reward w (ticket z.E r t j) (ticket z.E r u j) by standardize; rfl]
      exact step (by trop) (stake_norm h)
        ((m.lock h' (y j) w').low h x fr)
        ((n.lock h' (s j) w').low h x fr)
        (ticket_bounds ..) (ticket_bounds ..)
        (weight.imp_right fun a => ⟨a.1,ticket_anti _ _ a.2 _⟩))
  rw [m.last,n.last] at drop
  trop only [drop,payout_le z.E r ht hu swing w]

theorem earn (x : z.Node p X) (fr : r ∉ p.rows)
    (ht : |t| ≤ clockCap) (hu : |u| ≤ clockCap) (swing : |t-u| ≤ 4*T)
    (weight : w = 1 ∨ w = 0 ∧ u ≤ t)
    (y : Reserve r t Y) (s : Reserve r u Z) :
    payout z.E r w t u ≤ₐ[Q 499] (risk w X Y Z).val := by
  obtain ⟨f,m⟩ := roll r t u Y
  obtain ⟨g,n⟩ := roll r u t Z
  have p := paid x fr ht hu swing weight y s m n
  have : 0 ≤ risk w X (f 0) (g 0) := by unfold risk; rtrop only [weight]
  rtrop only [p,this]

end Bourse
end OAI.NumberTheory.RankCircuits
