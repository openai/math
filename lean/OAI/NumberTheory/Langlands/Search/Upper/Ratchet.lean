module

public import OAI.NumberTheory.Langlands.Route
import OAI.Combinatorics.Langlands.GapSup
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.Score.Crossing
import OAI.NumberTheory.Langlands.RankedMoments

/-!
# A ratchet lemma

To lift order relative to a score with approximately split levels.
Round to a finite mesh, then change levels one by one by adding
scaled indicators. Each step has arbitrarily small error.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Search.Upper
open Score MeasureTheory

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]

/-- Increment formula. -/
private theorem inc (f : Score L) (z : L) {r : ℝ} (hp : 0 ≤ r) (t : ℝ) :
    (f + (ind z).scale r).ge t = f.ge t ⊔ (f.ge (t-r) ⊓ z) := by
  classical
  let G := f.pairGrid (ind z)
  have rf := f.realizes_fst (ind z)
  have rz := f.realizes_snd (ind z)
  have cut : G.cut {ω | 1 ≤ ω.2} = z :=
    (rz.cut_ge 1).trans (by simp [ge_ind])
  have e := rz.event_ge 1
  have ri := G.realizes_ind e
  rw [cut] at ri
  rw [← (rf.add (ri.scale hp)).cut_ge t, ← rf.cut_ge, ← rf.cut_ge]
  apply Eq.trans _ (congrArg₂ (· ⊔ ·) rfl (congrArg₂ (· ⊓ ·) rfl cut))
  rw [← G.cut_inter (rf.event_ge _) e, ← G.cut_union (rf.event_ge _) ((rf.event_ge _).inter e)]
  congr 1
  ext ω
  by_cases h : 1 ≤ ω.2
  · simp [Set.indicator, h]
    exact fun hh => hh.trans (le_add_of_nonneg_right hp)
  · simp [Set.indicator, h]

namespace Ratchet

private def snap (a r x : ℝ) := a + ⌊(x-a)/r⌋ * r

variable {a r : ℝ}

private theorem mono (hp : 0 < r) : Monotone (snap a r) := by
  intro x y h
  unfold snap
  gcongr

private theorem bounds (hp : 0 < r) (x : ℝ) :
    snap a r x ≤ x ∧ x ≤ snap a r x + r := by
  have lo := (le_div_iff₀ hp).mp (Int.floor_le ((x-a)/r))
  have hi := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one ((x-a)/r))
  unfold snap
  constructor <;> linarith

private def round (a : ℝ) (hp : 0 < r) (f : Score L) : Score L :=
  f.map _ (mono (a:=a) hp)

private theorem window (hp : 0 < r) (f : Score L) {j : ℕ} {t}
    (lo : a + j*r < t) (hi : t ≤ a + j*r+r) :
    (round a hp f).ge t = f.ge (a+j*r+r) := by
  rw [round, ← (f.realizes.map _ (mono hp)).cut_ge, ← f.realizes.cut_ge (a+_+_)]
  congr 1
  ext x
  change t ≤ snap a r x ↔ _
  constructor
  · intro hx
    have h := lo.trans_le hx
    rw [snap, add_lt_add_iff_left, mul_lt_mul_iff_left₀ hp] at h
    have k : (j:ℤ)+1 ≤ ⌊(x-a)/r⌋ := by
      exact Int.add_one_le_iff.mpr (by exact_mod_cast h)
    rw [Int.le_floor, le_div_iff₀ hp] at k
    push_cast at k
    change a + j*r+r ≤ x
    linarith only [k]
  · intro hx
    refine hi.trans ?_
    change a + j*r+r ≤ x at hx
    have k : (j:ℤ)+1 ≤ ⌊(x-a)/r⌋ := by
      rw [Int.le_floor, le_div_iff₀ hp]
      push_cast; linarith only [hx]
    rw [add_assoc, ← add_one_mul, snap]
    gcongr
    exact_mod_cast k

omit [Ranked L] [CutOK L] in
private theorem range {b} (hp : 0 < r) {f : Score L} (hf : f.InRange a b) :
    (round a hp f).InRange a b := by
  exact (hf.map _ (mono hp)).mono (by simp [snap]) (bounds hp b).1

private theorem dist (a : ℝ) (hp : 0 < r) (f : Score L) :
    (f.d2 (round a hp f))^2 ≤ den L * r^2 := by
  rw [round, f.realizes.d2 (f.realizes.map _ (mono hp)), Real.sq_sqrt (integral_nonneg
    (fun _ => sq_nonneg _))]
  calc
    _ ≤ ∫ _ : ℝ, r^2 ∂f.grid.law := by
      apply integral_mono_of_nonneg (.of_forall (fun _ => sq_nonneg _)) (integrable_const _)
      refine .of_forall fun x => pow_le_pow_left₀ ?_ ?_ _
      · exact sub_nonneg.mpr (bounds hp x).1
      · exact sub_le_iff_le_add'.mpr (bounds hp x).2
    _ = _ := by rw [integral_const, f.grid.total]; rfl

private def mix (a : ℝ) (hp : 0 < r) (f k : Score L) (j : ℕ) : Score L :=
  (round a hp f) ⊔ ((round a hp k) ⊓ constant (a+j*r))

variable {f k : Score L}

omit [Ranked L] [CutOK L] in
private theorem order (a : ℝ) (hp : 0 < r) (h : f ≤ k) :
    round a hp f ≤ round a hp k := by
  refine le_iff_gt.mpr fun t => ?_
  rw [round, round, gt_map, gt_map]
  exact iSup₂_mono fun s _ => h s

private theorem level (a : ℝ) (hp : 0 < r) (h : f ≤ k) (j : ℕ) (t : ℝ) :
    (mix a hp f k j).ge t =
      if t ≤ a + j*r then (round a hp k).ge t else (round a hp f).ge t := by
  rw [mix, ge_sup, ge_inf, ge_constant]
  split
  · rw [inf_top_eq, sup_of_le_right (order a hp h t)]
  · rw [inf_bot_eq, sup_bot_eq]

private theorem level_error (a : ℝ) (hp : 0 < r) (h : f ≤ k) (j : ℕ)
    (v : L) (t : ℝ) :
    let z := a + j*r+r
    let x := v ⊓ k.ge z
    rdist ((mix a hp f k j + (ind x).scale r).ge t)
        ((mix a hp f k (j+1)).ge t) ≤
      rk (f.ge z ⊓ v) + gap ⊤ (f.ge z ⊔ v) := by
  intro z x
  have lo : a + j*r < z := lt_add_of_pos_right _ hp
  have kx : x ≤ (round a hp k).ge z := by
    rw [window hp k lo le_rfl]
    exact inf_le_right
  rw [inc _ _ hp.le, level _ _ h j t, level _ _ h j (t-r), level _ _ h (j+1),
    show a + ↑(j+1)*r = z by unfold z; push_cast; ring]
  by_cases hi : t ≤ z
  · rw [ite_eq_left hi, ite_eq_left (sub_le_iff_le_add.mpr hi),
      inf_of_le_right (kx.trans (ge_antitone _ ((sub_le_self t hp.le).trans hi)))]
    split
    · rw [sup_of_le_left (kx.trans (ge_antitone _ hi)), rdist_self]
      exact add_nonneg (rk_nonneg _) (gap_nonneg ..)
    · rename_i ng
      rw [window hp f (not_le.mp ng) hi, window hp k (not_le.mp ng) hi]
      change rdist (f.ge z ⊔ (v ⊓ k.ge z)) (k.ge z) ≤ _
      rw [← sup_inf_assoc_of_le _ (h z), rdist_of_le inf_le_right, inf_comm]
      exact (gap_mono_left (le_top (a := k.ge z)) (f.ge z ⊔ v)).trans
        (le_add_of_nonneg_left (rk_nonneg _))
  · have gt : a+j*r < t-r := lt_sub_iff_add_lt.mpr (not_le.mp hi)
    rw [ite_eq_right hi, ite_eq_right gt.not_ge, ite_eq_right (lo.trans (not_le.mp hi)).not_ge,
      rdist_comm, rdist_of_le le_sup_left, sup_comm, ← gap_eq]
    have le : (round a hp f).ge (t-r) ≤ f.ge z := by
      apply le_trans (ge_antitone _ (min_le_left _ z))
      rw [window hp f (lt_min gt lo) (min_le_right ..)]
    exact (sub_le_self _ (rk_nonneg _)).trans
      ((rk_mono (inf_le_inf le (inf_le_left (b := k.ge z)))).trans
        (le_add_of_nonneg_right (gap_nonneg ..)))

public theorem path {R r : ℝ} (rp : 0 < R) (hp : 0 < r) {m : ℕ} (span : 2*R ≤ m*r)
    {f k : Score L} (hf : f.InRange (-R) R) (hk : k.InRange (-R) R)
    (split : Split f) (h : f ≤ k) :
    ∃ X : ℕ → Score L, (∀ j, (X j).L2) ∧
      (f.d2 (X 0))^2 ≤ den L * r^2 ∧
      ((X m).d2 k)^2 ≤ den L * r^2 ∧
      ∀ (j : ℕ) (ε : ℝ), 0 < ε →
        ∃ z : L, ((X j + (ind z).scale r).d2 (X (j+1)))^2 ≤ ε := by
  have F := range hp hf
  have K := range hp hk
  have o := order (-R) hp h
  have ran (j : ℕ) : (mix (-R) hp f k j).InRange (-R) R :=
    ⟨F.1.trans le_sup_left, sup_le F.2 (inf_le_left.trans K.2)⟩
  refine ⟨_,fun j => (ran j).l2, ?_, ?_, ?_⟩
  · rw [mix, Nat.cast_zero, zero_mul, add_zero, sup_of_le_left (inf_le_right.trans F.1)]
    exact dist _ _ _
  · rw [mix, inf_of_le_left (K.2.trans (by
      exact constant_mono (by linarith))), sup_of_le_right o, d2_comm]
    exact dist _ _ _
  intro j ε ep
  obtain ⟨v,hv⟩ := split (-R+j*r+r) (ε / (8*(R+r)^2)) (by positivity)
  let x := v ⊓ k.ge (-R+j*r+r)
  refine ⟨x,?_⟩
  apply le_trans _ (le_of_eq (mul_div_cancel₀ ε (show 8*(R+r)^2 ≠ 0 by positivity)))
  apply d2_sq_le_of_ge_rdist (by positivity) (by positivity)
  · exact ((ran j).add ((inRange_ind x).scale hp.le)).mono (by linarith) (by linarith)
  · exact (ran _).mono (by linarith) (by linarith)
  · exact fun t _ _ => (level_error _ hp h j v t).trans hv.le

end Ratchet
end OAI.NumberTheory.Langlands.Search.Upper
