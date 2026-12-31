module

public import OAI.NumberTheory.Langlands.LatticeModifications.DeskLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Turnstile
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Big
import OAI.NumberTheory.Langlands.LatticeModifications.VocalLaws
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.PayCompose
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Scanner pricing
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands
open Rates Real

variable {m : Micro}

namespace Rates

variable {u H t : ℝ}

/-- Also useful when t=0, to bound rank inflation by powers. -/
lemma BrashM.mass (hm : BrashM m) (ht : |t| ≤ m.M ^ (0.01 : ℝ)) :
    exp (-(m.peak ^ 2)/2 - m.M ^ (0.03 : ℝ)) ≤ m.leafTail t := by
  have lo : -(m.peak ^ 2/2) ≤ t := by
    growth unfold [Micro.peak,Micro.nu] [hm,ht]
  have f : (t^2 / 2 + |t| *2 + 4)/m.peak^2 ≤ 1/2 := by
    rw [← sq_abs t]
    growth unfold [Micro.peak,Micro.nu] [hm,ht,abs_nonneg t]
  calc
    _ ≤ 1/2 * (m.tail * exp (-t)) := by
      growth unfold [Micro.tail,Micro.peak,Micro.nu] [hm,ht,pi_pos,pi_le_four]
    _ ≤ _ := by
      have z := (m.leafTail_bound lo).trans
        (mul_le_mul_of_nonneg_right f (by positivity))
      linarith only [(abs_le.mp z).1]

variable {X : Type*} [MetricSpace X] {x y : X}

lemma SaleOK.expense (p : SaleOK m u H t x y) (hm : BrashM m) :
    ∃ k δ, Expense m u H k δ ∧ δ/k + δ*H ≤ saleTol m u t ∧
      toll (-(m.peak ^ 2)/2 - t) (saleSlack m u / 2) (dist x y) k ≤ δ := by
  refine ⟨m.M / u, exp (-(m.peak ^ 2)/2 - m.M ^ (0.29 : ℝ)),
    ⟨p.u_pos,p.H_pos.le,div_pos m.M_pos p.u_pos,?_⟩, ?_, ?_⟩
  · growth unfold [Micro.peak,Micro.nu] [hm]
  · growth unfold [saleTol,saleLeak] [hm, p.H_le,p.H_pos,p.u_pos,hm.mass p.q_le]
  · growth unfold [toll,saleSlack] [hm,p.short,p.u_pos,p.q_le,dist_nonneg (x:=x) (y:=y)]

end Rates

open scoped Ac


variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
 {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
 [LocalCore C] [SemTensor C] [TailTensor C]

namespace Vocalist.Valid

variable {q : Vocalist R p C} (h : q.Valid)

lemma studio (h : q.Valid) : Studio q.vocal :=
  ⟨h.vocal, fun x => Portrait.exists_iff.mpr (h.realized x)⟩

/-- Origin isometric presentation for probe sales. -/
def till (A : Lab K) : Portrait (q.vocal.draw (A:=A) 0) (q.rep.wire A) :=
  ⟨.refl _, (by rw [h.vocal.cold]; rfl)⟩

lemma till_patch (A : Lab K) (H : ℝ) (s : Sb (q.rep.fiber.wire A)) :
    (h.till A).patch H s = genRed H s := by
  unfold Portrait.patch
  change genRed _ ((aid _).push _) = _
  rw [Mor.aid_push]


variable [VelocityKit.{0}]

section
variable {Leg : Type} [Fintype Leg] {c : ClockData Leg}
  {S : Chassis c} {l : m.Leaf} (q : Vocalist R p C)

private def slip (x : Chip) (t : ℝ) (s : S.Songs p m l) :
    Stake q.geo (S.leafLab R x m l) := ⟨q.vox.songDir x s,m.peak^2+t⟩

private lemma cut (x : Chip) (t : ℝ) (s : S.Songs p m l) :
    q.vox.leaf x s t ≤ (slip q x t s).cut q.vocal := by
  unfold Vox.leaf
  split
  · exact le_rfl
  · exact bot_le

private lemma cost (x : Chip) (t : ℝ) (s : S.Songs p m l) (ht : (q.vox.vibe s).Taut x) :
    (slip q x t s).tax = -(m.peak ^ 2)/2-t ∧
    dist (slip q x t s).dir 0 ≤ 2*m.peak := by
  have speed : dist (slip q x t s).dir 0 ^ 2 = m.peak ^ 2 :=
    (((q.vox.vibe s).voltage x).speed).trans ht.voltage
  constructor
  · rw [Stake.tax,speed]
    simp only [slip]
    ring
  · have := sq_le_sq.mp speed.le
    rw [abs_of_pos m.peak_pos, abs_of_nonneg dist_nonneg] at this
    linarith only [this,m.peak_pos]

end

variable [ResidueKit.{0}] [Subsingleton (Eval C)] [BT.AptAPI.{0}] [TangentAPI.{0,0}]

include h

theorem merchant_of_returns (r : Returns C) (hm : BrashM m) :
    q.vox.Merchant m := by
  intro Leg iLeg c S l x u H t b p a ι iι s lo hi sold
  obtain ⟨k,δ,E,tol,price⟩ := p.expense hm
  obtain ⟨_,⟨d⟩⟩ := h.studio.portray b
  obtain ⟨w⟩ := (inferInstance : Nonempty (Stand (h.till _) d a))
  have ranks : q.vox.RankLaw := h.vocal.rankLaw ..
  suffices g : Pays H (fun i => genRed H (q.vox.leaf x (s i) t))
      (m.leafTail t) lo (fun i => max (hi i) 0) (saleTol m u t) by
    intro B z z'
    have e (i : ι) : spend (max (hi i) 0) (z' i) = spend (hi i) (z' i) := by
      rcases le_total 0 (hi i) with gt|le
      · rw [max_eq_left gt]
      · simp [spend, max_eq_right le, tau_nonpos le]
    simpa only [e] using g B z z'
  refine Pays.of_push ((win H).map w.left) (pays_of_invoice fun i => ?_)
  rw [← till_patch h]
  constructor
  · refine (w.rich h.studio E r (cut q x t (s i)) (ranks.leaf_le ..) ?_).weaken le_rfl tol
    by_cases ht : (q.vox.vibe (s i)).Taut x
    · exact .inr ⟨((sold i).1 ht).2, (ranks.rk_leaf _ _ _ ht).ge,
        (cost q x t (s i) ht).1.symm ▸ price⟩
    · exact .inl ((sold i).2 ht)

  · have tz := (le_add_of_nonneg_right (mul_nonneg E.nn E.width)).trans tol
    refine (w.sealed h.studio E (cut q x t (s i)) ?_).weaken le_rfl tz
    by_cases ht : (q.vox.vibe (s i)).Taut x
    · exact .inr ⟨((sold i).1 ht).1, (cost q x t (s i) ht).1.symm ▸ price⟩
    · exact .inl (by rw [Vox.leaf, ite_eq_right ht])

theorem cashier_of_returns (r : Returns C) (hm : BrashM m) :
    q.Cashier m := by
  intro Leg iLeg c S l x u H t b p a _ A d
  obtain ⟨k,δ,E,tol,price⟩ := p.expense hm
  obtain ⟨w⟩ := (inferInstance : Nonempty (Stand (h.till _) d a))
  refine ⟨⟨((win H).map w.left).ker,?_⟩,?_⟩
  · intro s lo low
    unfold genTail
    rw [← till_patch h]
    refine Sealed.reserve (killed_win ..) _
      ((w.sealed h.studio E (cut q x t s) ?_).weaken le_rfl
        ((le_add_of_nonneg_right (mul_nonneg E.nn E.width)).trans tol))
    by_cases ht : (q.vox.vibe s).Taut x
    · exact .inr ⟨low,(cost q x t s ht).1.symm ▸ price⟩
    · exact .inl (by rw [Vox.leaf, ite_eq_right ht])
  · intro ι _ s R' rdy e live z hz hz' t' ht'
    simp_rw [genTail, ← till_patch h]
    refine (w.win_gain h.studio E r Finset.univ _ _ (fun i _ => cut q x t (s i))
      (fun i _ => live i) ?_ hz hz' t' (fun i _ => ht' i) rdy).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left tol (by positivity)))
    intro i _
    by_cases ht : (q.vox.vibe (s i)).Taut x
    · obtain ⟨e,hv⟩ := cost q x t (s i) ht
      exact .inr ⟨hv,e.symm ▸ price⟩
    · exact .inl (by rw [Vox.leaf, ite_eq_right ht])

end Vocalist.Valid
end OAI.NumberTheory.Langlands.LatticeModifications
