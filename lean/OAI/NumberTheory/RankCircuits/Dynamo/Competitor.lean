module
public import OAI.NumberTheory.RankCircuits.Dynamo.Sparks

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo.Zoom
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

/-- Knots spaced by block. -/
abbrev blockN := powerN 0 21370

theorem block_tick : (blockN:ℝˢ) * tick = block := by
  have b : (blockN:ℝˢ) = U ^ 21370 := powerN_cast ..
  unfold tick W block
  rw [b,show 21370 = 890 + 1024 * 20 from rfl,pow_add,pow_mul,
    ← mul_div_assoc,mul_one,mul_div_cancel_right₀ _ (by trop)]

@[internal] def crumb (j : ℕˢ) := ((j%blockN:ℕˢ):ℝˢ)*tick

@[trop_trigger crumb] theorem crumb_bounds (j) : 0 ≤ crumb j ∧ crumb j + tick ≤ block := by
  have k : (j%blockN)+1 ≤ blockN := by
    have p : 0 < blockN := powerN_pos ..
    standardize with p; exact Nat.mod_lt _ p
  xrtrop +cash [block_tick] unfold [crumb]

@[simp] theorem crumb_zero : crumb 0 = 0 := by standardize; simp

set_option exponentiation.threshold 22000 in
@[simp] theorem crumb_span : crumb spanMax = 0 := by
  have d : blockN ∣ spanMax := dvd_mul_of_dvd_right
    (pow_dvd_pow (QN 0) (show 21370 ≤ 21402 by decide)) 2
  standardize with d; simp [Nat.mod_eq_zero_of_dvd d]

theorem crumb_next (j) :
    crumb (j+1) = crumb j + tick ∨ (crumb (j+1) = 0 ∧ crumb j + tick = block) := by
  have n : 0 < blockN := powerN_pos ..
  have b := block_tick
  unfold crumb

  have k : (j+1)%blockN = j%blockN+1 ∨
      ((j+1)%blockN = 0 ∧ j%blockN+1=blockN) := by
    suffices ∀ (q : ℕˢ), 0 < q →
        (j+1)%q = j%q+1 ∨ ((j+1)%q = 0 ∧ j%q+1=q) from this blockN n
    standardize; intro q p
    rw [← Nat.mod_add_mod j]
    rcases (show j%q+1≤q from Nat.mod_lt j p).eq_or_lt with e|e
    · right; rw [show j%q+1=q from e]; simp
    · exact Or.inl (Nat.mod_eq_of_lt e)
  xrtrop +cash

theorem tick_bound {j : ℕˢ} (jk : j ≤ spanMax) :
    0 ≤ (j:ℝˢ)*tick ∧ (j:ℝˢ)*tick ≤ 2*T := by
  xrtrop +cash [span_tick,(spanMax:ℝˢ)*tick]

/-- Error velocity for benchmark. -/
@[trop_unfold] def dr := ρ (tick/U^16)

namespace Voice

variable {A : Arena topS} [A.BoxCompact] {E : EC.Env} {V : A.Obj} (v : Voice E V)

def piece (t : ℝˢ) (b : 𝕜) :=
  (v.knot seed t).seg (v.knot seed (t-block)) (b / ρ block)

def competitor (t : ℝˢ) (j : ℕˢ) :=
  v.piece (t-j*tick + crumb j) (readout (crumb j))

@[legal] theorem legal_piece : Legal v.piece := by
  unfold piece; simp_rw [div_eq_mul_inv]; legal

@[legal] theorem legal_competitor : Legal v.competitor := by unfold competitor; legal


theorem competitor_eq (t) {j} (z : crumb j = 0) :
    v.competitor t j = v.knot seed (t-j*tick) := by
  simp [competitor,piece,z,show readout 0 = 0 by xrtrop]

theorem competitor_next (t j) :
    v.competitor t (j+1) = v.piece (t-j*tick + crumb j) (readout (crumb j) + ρ tick) := by
  rcases crumb_next j with k | ⟨z,k⟩
  · unfold competitor; congr 1
    · rw [k]; push_cast; ring
    xrtrop
  rw [competitor_eq _ _ z,piece,
    show (readout (crumb j) + ρ tick) / ρ block = 1 by xrtrop,Pt.seg_one,
    ← k]
  push_cast; congr 1; ring


private theorem ratio (j : ℕˢ) :
    let a := readout (crumb j) / ρ block
    let b := (readout (crumb j) + ρ tick) / ρ block
    0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧ |a-b| = ρ tick / ρ block := by
  have p : 0 ≤ ρ tick ∧ 0 < ρ block := by rtrop
  have q : 0 ≤ readout (crumb j) ∧ readout (crumb j) + ρ tick ≤ ρ block := by xrtrop
  xtrop

private theorem speed_calc {d : 𝕜} (p : 0 ≤ d) (q : d ≤ ρ block + ρ (U^842)) :
    (ρ tick / ρ block * d)^2 ≤ ρ tick ^ 2 + dr^2 := by
  let E := ρ tick / ρ block * ρ (U^842)
  have b : 0 ≤ ρ tick ∧ 0 < ρ block := by rtrop
  have g : 2 * ρ tick * E + E^2 ≤ dr^2 := by unfold E; rtrop
  have k : ρ tick / ρ block * d ≤ ρ tick + E := by cash
  xtrop [ρ tick + E + ρ tick / ρ block * d]

variable {t : ℝˢ} (ht : |t| ≤ clockCap/3)
include ht

theorem speed {j} (jk : j < spanMax) :
    (v.competitor t j).d (v.competitor t (j+1)) ^ 2 ≤ ρ tick ^ 2 + dr^2 := by
  have k := tick_bound jk.le
  obtain ⟨a,b,c,d,e⟩ := ratio j
  rw [competitor_next,competitor,piece,piece,Pt.d_seg_same _ _ a b c d,e]
  exact speed_calc (Pt.d_nonneg ..) (v.seed_step (by trop) (by xtrop))

theorem competitor_force {j} (jk : j ≤ spanMax) :
    v.force (t-j*tick) (v.competitor t j) ≤ dr^2 := by
  have k := tick_bound jk
  have low {a} (p : |a-(t-j*tick)| ≤ block) :
      v.force (t-j*tick) (v.knot seed a) ≤ dr^2 := by
    rw [knot_seed]
    have w := v.spark_force (show |a-2*block| ≤ clockCap by trop)
      (show |t-j*tick| ≤ clockCap by trop) (by xtrop)
    rtrop only [w]
  obtain ⟨a,b,_⟩ := ratio j
  refine (Loss.convex _ _ _ a b).trans ?_
  have q := low (a:=t-j*tick+crumb j) (by xtrop)
  have r := low (a:=t-j*tick+crumb j-block) (by xtrop)
  cash only [a,b,q,r]

theorem competitor_close {j} (jk : j ≤ spanMax) :
    (v.competitor t j).d (v.knot seed (t-j*tick)) ≤ 2 * ρ block := by
  have k := tick_bound jk
  have low {a} (p : |a-(t-j*tick)| ≤ block) :
      (v.knot seed a).d (v.knot seed (t-j*tick)) ≤ 2 * ρ block :=
    (v.seed_step (by trop) p).trans (by xrtrop only)
  obtain ⟨a,b,_⟩ := ratio j
  refine (Pt.d_seg _ _ _ a b).trans ?_
  have q := low (a:=t-j*tick+crumb j) (by xtrop)
  have r := low (a:=t-j*tick+crumb j-block) (by xtrop)
  cash only [a,b,q,r]

end Voice
end OAI.NumberTheory.RankCircuits.Dynamo.Zoom
