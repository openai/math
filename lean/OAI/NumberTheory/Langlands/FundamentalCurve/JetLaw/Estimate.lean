module
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window

public import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.LowBox.LowAge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermExactAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.HighFlags
import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermSparse
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Restriction

/-!
# High grade upper bound
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw

open ArithmeticIntersections Arith Filter

namespace LowBox

variable {R : Arith} {P : PrimePlaces R} {L} {t : Tape P L}
variable (ht : t.Valid) (e : LowBox L) (w : ℝ) (γ : ReturnGerm P)
include ht

theorem uses : ∀ᶠ i in γ.filter, i.2.1 ∈ t.uses :=
  (γ.avoid_sparse ht.sparse).mono fun _ h => not_not.mp h

theorem good : γ.Good := ⟨_,ht.places, uses ht γ⟩

theorem valid : γ.Valid (e.low t w) where
  isLocal := Eventually.of_forall fun _ => Place.isLocal_reduce ..
  bounded := by
    refine ⟨max e.d 0 * (t.mult * (e.h * e.B.band.len)), Eventually.of_forall fun i => ?_⟩
    rw [low, i.2.scaledLen_depth, ht.rankS, Box.mass]
    simp only [C, FBand.shift_len, le_rfl]

variable [GermExactAPI] [IsDense R] [HaveTapeRow] [Ambient R]

private theorem estimateAux (Z : (t.S e.B w).Cut) (δ : ℝ) (hd : 0 < δ) :
    gap ⊤ (γ.push (e.arrow t w) (γ.bar (t.S e.B w) e.d fun _ => Z)) ≤
      (e.h + δ) * e.B.band.upper * gap ⊤ Z := by
  let A := t.S e.B w
  have g := good ht γ
  have v := γ.depthValid A e.d
  have u := e.valid ht w γ
  have c := v.gc u (e.arrow t w)
  have surj : γ.push (e.arrow t w) ⊤ = ⊤ :=
    v.push_top u _ ((uses ht γ).mono fun i hi =>
      ht.comparison_epi hi (ht.cross_comparison hi (e.cross i.2.1)) w)
  rw [← surj, c, c.u_l]
  let q := min ((e.h + δ) * e.B.band.upper) e.d
  have dq : q ≤ e.d := min_le_right ..
  have pos := e.B.band.upper_pos
  have qpos : 0 ≤ q := le_min (mul_nonneg (add_pos e.pos hd).le pos.le) e.nonneg
  apply le_trans _ (mul_le_mul_of_nonneg_right (show q ≤ _ from min_le_left ..) (gap_nonneg ..))
  have vis := A.visible_of_dense
  apply high_flags (fun X => γ.bar A e.d fun _ => X) (g.bar_top ..)
    (fun X Y => g.bar_sup _ (vis X) (vis Y)) (γ.mark A e.d q) _ _ _
    (t.ageGeneric e.B w) e.B.pos.le hd (t.ageGeneric_zero ..) (ht.ageGeneric_age ..)
  · intro x y hx le hy small
    refine ⟨ht.ageGeneric_anti e.B w le, ?_⟩
    by_cases k : e.d ≤ q
    · rw [γ.mark_of_ge A k]
      exact inf_le_right.trans bot_le
    rw [γ.mark_cutOf, min_eq_right dq, ← γ.cutOf_bot, v.pull_cutOf u]
    apply v.cutOf_le
    have : (e.h + δ) * e.B.band.upper ≤ q :=
      le_min le_rfl (not_le.mp fun h => k (le_min h le_rfl)).le
    filter_upwards [uses ht γ] with i hi
    simp only [Pi.inf_apply, Pi.sup_apply, Mor.pull_bot]
    exact e.grade ht hi hx le hy
      ((mul_le_mul_of_nonneg_right (by linarith) pos.le).trans this) dq
  · intro X Y
    rw [← g.inflate_bar A dq, ← γ.project_gc, g.project_bar A dq, g.gap_bar _ (vis _) (vis _),
      max_eq_left qpos]


theorem estimate (Z : (t.S e.B w).Cut) :
    gap ⊤ (γ.push (e.arrow t w) (γ.bar (t.S e.B w) e.d fun _ => Z)) ≤
      e.h * e.B.band.upper * gap ⊤ Z := by
  let f := fun δ => (e.h + δ) * e.B.band.upper * gap ⊤ Z
  have tend : ContinuousAt f 0 := by unfold f; fun_prop
  simpa [f] using ge_of_tendsto (tend.continuousWithinAt (s := Set.Ioi 0))
    (eventually_mem_nhdsWithin.mono fun δ => e.estimateAux ht w γ Z δ)

end LowBox

theorem high [GermExactAPI] [HaveTapeRow] : HighAPI where
  bound ht e w γ := by
    refine ⟨e.valid ht w γ, e.estimate ht w γ, ?_⟩
    intro Z ε hε
    have h := (e.estimate ht w γ Z).trans_lt (lt_add_of_pos_right _ hε)
    have u := e.valid ht w γ
    unfold ReturnGerm.bar ReturnGerm.specialize at h
    rw [← γ.cutOf_top, (γ.depthValid _ _).push_cutOf u] at h
    exact ((u.tendsto_gap ..).eventually (gt_mem_nhds h)).mono fun _ => le_of_lt

end OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw
