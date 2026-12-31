module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eye
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Recede
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Trade
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Dome.Job

/-!
# Static firing test

A single tape formed from a challenge certifies the flash test.
Its stopping threshold lies within clearance range of the infimum by
construction. Thus a positive low point exists, while receding comparison
still excludes deep shortfall in the entire low region.

The test parameters are uniform across widths as long as the ratios
of gradation are kept fixed.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Dome

open Campaign
open Set Filter Topology Sampling Scene Duo AG

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
  {f : Fan S} {T : Trait S} {N : Precision S} {D : Setting R}
  (P : Dome D f) (e : Season f F)


/-- Fitting into a booth. `g` is the comparator. -/
structure Ready (waves : (S.Panel → ℝ) → P.Pic) (G : P.Pic) (Φ : P.Fees) (δ : ℝ)
    (t : ℝ) (w : S.duo.Panel → ℝ) (j : ℝ) (d : P.Fees)
    (g : Sticker D.plaques e.Pair) : Prop where
  margin : P.Margin e j d
  grad : t • G - P.gradient waves w j d ∈ P.M.special.gd.weak
  select (a) : ∀ y ∈ e.here, g a y < P.marker e j d a y → δ ≤ P.survey e a y Φ

variable {P e}

/-- Reserve `η` for the tape; use half for near minimization. -/
private lemma reserve {X : Type} (cost : X → ℝ) {ε η t : ℝ}
    (pt : 0 < t) (lo : ∃ x, cost x < -ε) (bd : BddBelow (range cost))
    (pη : 0 < η) (le : η ≤ ε / 2) :
    ∃ v m, v ≤ 0 ∧ (∀ x, v ≤ cost x) ∧ m ≤ 0 ∧ t * m ≤ -η ∧ m * t = v + η ∧
      ∃ x, cost x < t * (m - (η / 2) / t) := by
  let v := sInf (range cost)
  let m := (v + η) / t
  obtain ⟨x,lx⟩ := lo
  have floor x : v ≤ cost x := csInf_le bd (mem_range_self _)
  have vm : v ≤ 0 := by linarith only [floor x, lx, pη, le]
  have tm : t * m = v + η := mul_div_cancel₀ _ pt.ne'
  have cmp : t * m ≤ -η := by linarith only [floor x, lx, le, tm]
  have pm : m ≤ 0 := by
    apply le_of_not_gt
    intro z
    exact (mul_pos pt z).not_ge (cmp.trans (neg_nonpos.mpr pη.le))
  refine ⟨v, m, vm, floor, pm, cmp, (mul_comm ..).trans tm, ?_⟩
  have b : v < t * (m - (η / 2) / t) := by
    rw [mul_sub, tm, mul_div_cancel₀ _ pt.ne']
    linarith only [pη]
  obtain ⟨-, ⟨y,rfl⟩, low⟩ := exists_lt_of_csInf_lt ⟨_,mem_range_self x⟩ b
  exact ⟨y,low⟩

variable [Roofs] [RadialRoofs]
variable {waves : (S.Panel → ℝ) → P.Pic}
  (h : P.Excellent T N) (he : e.Active T N)
  (ws : ∀ r : ℝ, ∀ v, waves (r • v) = r • waves v)
include h he ws

lemma shots {t ε} (pt : 0 < t) (pε : 0 < ε) :
    ∃ ξ > 0, ∃ ν > 0, ∀ {G Φ δ w j d g}, P.Ready e waves G Φ δ t w j d g →
      (lamp e w).Shot (P.booth waves e G Φ δ) (P.marker e j d) g t ε ξ ν := by
  let η := min (ε/2) e.clearance
  have pη : 0 < η := lt_min (half_pos pε) he.clearance
  refine ⟨(η/2)/t, by positivity, η, pη, ?_⟩
  intro G Φ δ w j d g r a u M wave cap challenge
  have ca x : P.marker e j d a x ≤ M :=
    le_trans ((le_max_left ..).trans (cap x)) (add_zero _).le
  have fuse : (lamp e w).fuse u M = fun x => clip M (u x) := funext fun _ => add_zero _
  rw [fuse] at challenge ⊢
  let cost := fun x => clip M (u x) - P.marker e j d a x
  have lo : ∃ x, cost x < -ε := by
    obtain ⟨x,lx⟩ := challenge.low
    exact ⟨x, sub_lt_iff_lt_add.mpr (lx.trans_eq (by abel))⟩
  have cp x : 0 ≤ clip M (u x) := le_trans (le_max_right ..) (challenge.floor x)
  have bd : BddBelow (range cost) :=
    ⟨_, by rintro _ ⟨x,rfl⟩; exact sub_le_sub (cp x) (ca x)⟩
  obtain ⟨v,m,vm,vb,stop,gm,cut,low⟩ := reserve cost pt lo bd pη (min_le_left ..)
  have nn x : 0 ≤ u x := by
    obtain ⟨b,bx⟩ := wave.bound
    exact ((le_clip ((EReal.bot_lt_coe b).trans_le (bx x)).ne').mp (cp x)).2
  have chord : P.Recedes e a u := h.recedes he one_pos wave nn a
  refine ⟨m,gm, ?_, low⟩
  apply job_clipped ws he r.margin pt r.grad wave nn chord ca _ vm vb stop
  · rw [cut]
    exact add_le_add le_rfl (min_le_right ..)
  · intro y hy ly
    exact r.select a y hy (lt_of_le_of_lt ((le_max_left ..).trans (challenge.floor y)) ly)

lemma flashes {G Φ δ t w j d g} (pt : 0 < t)
    (r : P.Ready e waves G Φ δ t w j d g) :
    (lamp e w).Flashes (P.booth waves e G Φ δ) (P.marker e j d) g t := by
  intro ε pε
  obtain ⟨ξ,pξ,ν,pν,k⟩ := shots h he ws pt pε
  exact ⟨ξ,pξ,ν,pν,k r⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Dome
