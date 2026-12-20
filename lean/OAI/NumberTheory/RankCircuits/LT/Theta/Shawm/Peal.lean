module
public import OAI.NumberTheory.RankCircuits.LT.Theta.Shawm.Bell
public import OAI.NumberTheory.RankCircuits.LT.Theta.Flute.Reply

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

namespace Theta

open Filter Topology XL Seed North
open scoped Classical
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {r : Row} {p : Nat.Primes}

namespace Duet
variable (t : Duet K L)

open Auto GL2 MeasureTheory
open scoped ComplexOrder
variable (v : Spot K (some p))

lemma pit (gp : Good L p) (x : t.J v) :
    ‖t.ι v v.pi.val⁻¹ * x‖ ≤ 1 ↔ ‖x‖ < 1 := by
  rw [norm_ι_mul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr v.pi.ne_zero),
      mul_one,Spot.coe_pi,v.norm_p]
  obtain ⟨w⟩ := t.over_nonempty v
  rw [t.norm_twins v w,max_le_iff,max_lt_iff,gp.bound,gp.bound,Spot.norm_p,Spot.norm_p]

lemma pit_one (gp : Good L p) (hs : t.Split v) (w : t.Over v) (x : t.J v) :
    ‖(t.pip v w)⁻¹.val * x‖ ≤ 1 ↔
      ‖x w‖ < 1 ∧ ‖x (t.twin v w)‖ ≤ 1 := by
  have ne := t.twin_ne v hs w
  rw [pip,← map_inv]
  change ‖t.pick v w w.val.pi⁻¹.val * x‖ ≤ 1 ↔ _
  rw [t.norm_twins v w,max_le_iff,Pi.mul_apply,Pi.mul_apply,pick_self,t.pick_ne v ne,
      one_mul,norm_mul,Units.val_inv_eq_inv_val,norm_inv,
      inv_mul_le_iff₀ (norm_pos_iff.mpr w.val.pi.ne_zero),mul_one,gp.bound,Spot.coe_pi]

private lemma flags (q : ℂ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (if max a b ≤ 1 ∧ a*b < 1 then q else 0) +
      q * (if max a b < 1 then 1 else 0) =
    q * ((if a < 1 ∧ b ≤ 1 then 1 else 0) + (if b < 1 ∧ a ≤ 1 then 1 else 0)) := by
  have e : max a b ≤ 1 ∧ a*b < 1 ↔ (a < 1 ∧ b ≤ 1) ∨ (b < 1 ∧ a ≤ 1) := by
    rw [max_le_iff]
    constructor
    · rintro ⟨⟨u,v⟩,w⟩
      rcases u.eq_or_lt with rfl | h
      · exact .inr ⟨by simpa using w,le_rfl⟩
      exact .inl ⟨h,v⟩
    · rintro (⟨u,v⟩ | ⟨v,u⟩)
      · exact ⟨⟨u.le,v⟩,(mul_le_of_le_one_right ha v).trans_lt u⟩
      · exact ⟨⟨u,v.le⟩,(mul_le_of_le_one_left hb u).trans_lt v⟩
  have e' : max a b < 1 ↔ (a < 1 ∧ b ≤ 1) ∧ (b < 1 ∧ a ≤ 1) :=
    max_lt_iff.trans ⟨fun ⟨u,v⟩ => ⟨⟨u,v.le⟩,v,u.le⟩, fun h => ⟨h.1.1,h.2.1⟩⟩
  simp only [e,e']
  by_cases h : a < 1 ∧ b ≤ 1 <;> by_cases k : b < 1 ∧ a ≤ 1 <;> simp [h,k,mul_add]

def peal (g : GL2 v.F) (x : t.J v) :=
  (∑ s ∈ v.reps, t.clang v (g * (upper s * diagA v.pi)) x) +
    t.clang v (g * diagD v.pi) x

variable [CFT.Post]

lemma law_peal : t.Law v v.pi (t.peal v) := by
  have h := t.law_clang v
  unfold peal
  apply Law.add
  · refine law_sum v.reps (fun s g => t.clang v (g * (upper s * diagA v.pi))) ?_
    intro s
    simpa only [map_mul,det_upper,det_diagA,one_mul,mul_one] using h.right (upper s * diagA v.pi)
  simpa only [det_diagD,mul_one] using h.right (diagD v.pi)

lemma hueSign_pi (gp : Good L p) : t.hueSign v v.pi = if t.Split v then 1 else -1 := by
  unfold hueSign
  split_ifs with h s s
  · rfl
  · have top : (t.qU v).range = ⊤ := by
      apply top_unique
      intro x _
      obtain ⟨n,u,hu,rfl⟩ := (gp.under t.i).factor v x
      obtain ⟨w,e,-⟩ := t.lift_unit v gp u hu
      exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ h n) ⟨w,e⟩
    have := t.shade_index v
    rw [top,Subgroup.index_top,ite_eq_right s] at this
    contradiction
  · exact (h (by rw [t.shade_split v s]; trivial)).elim
  · rfl

lemma peal_one (gp : Good L p) (x : t.J v) :
    t.peal v 1 x =
      (if ‖x‖ ≤ 1 ∧ ‖t.q v x‖ < 1 then (v.size : ℂ) else 0) +
        ((if t.Split v then 1 else -1) * v.size) * (if ‖x‖ < 1 then 1 else 0) := by
  have h (s : v.F) :
      t.clang v (upper s * diagA v.pi) x = v.ψ (t.q v x / v.pi.val * s) * t.bell v x := by
    have d : t.wail v (t.bell v) (diagA v.pi) = t.bell v := by
      simpa only [mul_one,wail_one] using t.wail_diag v (t.bell v) v.pi 1
    rw [clang,wail_up,d,det_diagA,chirp]
    congr 2
    ring
  simp only [peal,one_mul,h,← Finset.sum_mul]
  congr 1
  · rw [bell_def]
    by_cases hx : ‖x‖ ≤ 1
    · rw [v.reply (gp.under t.i) ((t.norm_q_le v x).trans (pow_le_one₀ (norm_nonneg _) hx))]
      simp [hx]
    · simp [hx]
  · rw [clang,wail_diagD,bell_def,swell_unit,t.hueSign_pi v gp,Spot.pi_mass]
    simp only [t.pit v gp,Complex.ofReal_inv,Complex.ofReal_natCast,div_inv_eq_mul]

lemma peal_nonsplit (gp : Good L p) (hs : ¬ t.Split v) :
    t.peal v = (fun _ _ => 0) := by
  apply (t.law_peal v).uniq (t.law_zero v _)
  funext x
  rw [peal_one _ _ gp,ite_eq_right hs]
  have e : ‖x‖ ≤ 1 ∧ ‖t.q v x‖ < 1 ↔ ‖x‖ < 1 := by
    rw [t.anisotropic v hs]
    exact ⟨fun h => by nlinarith [h.2], fun h => ⟨h.le,pow_lt_one₀ (norm_nonneg _) h (by decide)⟩⟩
  simp only [e]
  split <;> ring

lemma peal_split (gp : Good L p) (hs : t.Split v) (w : t.Over v) :
    t.peal v =
      (fun g x => v.size *
        (t.clang v g ((t.pip v w)⁻¹.val * x) +
         t.clang v g ((t.pip v (t.twin v w))⁻¹.val * x))) := by
  have h (w : t.Over v) := (t.law_clang v).scale (t.pip v w)⁻¹ (b:=v.pi)
      (by rw [map_inv,t.qU_pip v hs,mul_inv_cancel])
  apply (t.law_peal v).uniq (((h w).add (h (t.twin v w))).const_mul _)
  funext x
  simp only [clang,wail_one,bell_def,t.peal_one v gp, ite_eq_left hs, one_mul,t.pit_one v gp hs]
  rw [t.norm_twins v w,t.norm_q_twins v hs w,
      congrArg (fun u => ‖x u‖) (t.twin_twin v w)]
  exact flags _ _ _ (norm_nonneg _) (norm_nonneg _)

end Duet
end Theta
end OAI.NumberTheory.RankCircuits.LT
