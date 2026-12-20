/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Freight
public import OAI.NumberTheory.RankCircuits.Collision.Seal

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth HX HX.Obj Square Igneous Freeze VF

variable [PlaceAPI] {z : Archive}

set_option synthInstance.maxSize 4096


open SQ Eng Param Collision ScaleSeq Pas Prism

variable {ε : ℝˢ} (d : Recipe) (q : Strip) (j : d.Reg)


/-- Movement scale. -/
@[trop_unfold] def Pace (ε : ℝˢ) : Prop :=
  0 < ε ∧ ε ≺ 1 ∧ deskScale.Mod ε⁻¹

section
omit [PlaceAPI]

lemma Pace.eps (p : Pace ε) : Eps ε := by trop

lemma Recipe.rush_sq :
    ((|(beat d (d.number j) : ℝ)| + d.η) / d.N)^2 ≤ d.rush j := by
  cases j with
  | none =>
    rw [rush,fee,number,beat,ite_eq_left rfl]
    rw [div_pow]
    apply (div_le_self (sq_nonneg _) (one_le_pow₀ (by linarith [d.casts]))).trans
    cases d.rank <;> norm_num <;> cash [d.jitter,d.small]
  | some i =>
    rw [rush,peak,number,beat,ite_eq_right (by omega),tag]
    have : (0:ℝ) ≤ i.val := by positivity
    split <;> push_cast <;> cash [d.jitter,d.small,d.casts]

lemma marker_phase_sq (p : Pace ε) (i) :
    phase 1 (marker d q (d.number j) ε i)^2 ≤ std (d.rush j) * ε^2 := by
  have h := marker_bound d q (d.number j) p.1.le i
  have sb : 0 < shearBase := by trop only
  unfold phase
  generalize ((marker d q (d.number j) ε i : ℝˢ)) = k at *
  generalize shearBase = b at *
  standardize with h sb
  rw [Real.sqrt_one,div_one]
  have t := sq_le_sq.mpr (h.trans (le_abs_self _))
  apply (show (k / b)^2 ≤
    (((|(beat d (d.number j) : ℝ)| + d.η) / d.N)^2 * ε^2) by
      rw [div_pow, div_le_iff₀ (sq_pos_of_pos sb)]
      linear_combination t).trans
  exact mul_le_mul_of_nonneg_right (d.rush_sq j) (sq_nonneg _)

end

namespace Cab

lemma postmarked_word (F : Cab z) (p : Pace ε) :
    Postmarked (F.word d q (d.number j) ε) ε (d.rush j) where
  eps := p
  load := F.word_load _ _ _ _ p.eps
  pos := (sq_nonneg _).trans (d.rush_sq j)
  phases i := by rw [word_eq,icomp_apply]; exact marker_phase_sq d q j p _

theorem Freight.seal_pay {F : Cab z} {G : Gear z.rankR}
    (f : F.Freight G ε) (p : Pace ε) :
    AnchorPay z.torque deskScale ε (std G.m) (std (G.charge*d.rush j)) boot
      ((F.seal d q j p.eps).atSlot boot • F.lamp boot (std (x z.rankR G.m 0)))
      ((F.seal d q j p.eps).atSlot boot • F.lamp boot (std (y 0))) :=
  f _ _ (postmarked_word d q j F p)
