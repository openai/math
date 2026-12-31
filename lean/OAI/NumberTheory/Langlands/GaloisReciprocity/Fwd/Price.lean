module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.SlotTape.Cheap
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.LensBasic

/-!
# Marker cell continuity and approximation by rational boxes
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

open ArithmeticIntersections
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {U : Set Nat.Primes}
    {X : Type} [MeasurableSpace X] {σ : Measure X}
    {t : SlotTape R L X} {B C : Box L} {q : Probe L}
    {p : Nat.Primes} {j : ℤ} {r : ℝ}

open scoped symmDiff

theorem exists_ratBox_le (B : Box L) {x} (hx : x < B.mass) :
    ∃ C ≤ B, RatBox C ∧ x < C.mass := by
  have pos : 0 < B.band.hi - B.band.lo := B.band.len_pos
  obtain ⟨u,hu,hu'⟩ := exists_rat_btwn (max_lt B.pos ((div_lt_iff₀ pos).mpr hx))
  obtain ⟨up,hux⟩ := max_lt_iff.mp hu
  let l := max 0 (x / u : ℝ)
  have hl : l < B.band.hi - B.band.lo :=
    max_lt pos ((div_lt_iff₀' up).mpr ((div_lt_iff₀ pos).mp hux))
  obtain ⟨a,ha,ha'⟩ := exists_rat_btwn (show B.band.lo < B.band.hi - l by linarith)
  obtain ⟨b,hb,hb'⟩ := exists_rat_btwn ((lt_sub_iff_add_lt).mp ha' :
    (a:ℝ) + l < B.band.hi)
  obtain ⟨ab,k⟩ := max_lt_iff.mp (show l < (b:ℝ) - a by linarith)
  let C : Box L := ⟨⟨a,b,sub_pos.mp ab,
    (sub_le_sub hb'.le ha.le).trans B.band.short⟩,u,up⟩
  exact ⟨C,⟨⟨ha.le,hb'.le⟩,hu'.le⟩,
    ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨u,rfl⟩⟩,(div_lt_iff₀' up).mp k⟩

theorem exists_ratBox_lt (hL : 0 < L) {x d : ℝ} (hd : 0 < d) (hx : x < d) :
    ∃ B : Box L, RatBox B ∧ x < B.mass ∧ B.mass < d := by
  obtain ⟨y,hy,hy'⟩ := exists_between (max_lt hd hx)
  obtain ⟨yp,yx⟩ := max_lt_iff.mp hy
  obtain ⟨C,rfl⟩ := exists_box hL yp
  obtain ⟨B,hle,hb,hx⟩ := exists_ratBox_le C yx
  exact ⟨B,hb,hx,(mass_mono hle).trans_lt hy'⟩

theorem countable_ratBox : Set.Countable {B : Box L | RatBox B} := by
  let c := countable_range ((↑) : ℚ → ℝ)
  refine (c.prod (c.prod c)).preimage (f := fun B : Box L => (B.band.lo,B.band.hi,B.age)) ?_
  intro B C h
  obtain ⟨h₁,h⟩ := Prod.mk.inj h
  obtain ⟨h₂,h₃⟩ := Prod.mk.inj h
  exact Box.ext (FBand.ext h₁ h₂) h₃

theorem RatBox.shift (h : RatBox B) (n : ℤ) : RatBox (B.shift n) := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,age⟩ := h
  exact ⟨⟨a+n,by simp [ha]⟩,⟨b+n,by simp [hb]⟩,age⟩

theorem Probe.Valid.rat_high (h : q.Valid) (i) : RatBox (q.high i) :=
  (h.rational _).shift _

namespace SlotTape.Valid

variable (v : t.Valid P U σ) {s u : Set X} {ε c : ℝ}
include v

theorem dist_cell (hb : B.mass < t.width) (hs : MeasurableSet s) (hu : MeasurableSet u) :
    rdist ((t.mark B).cell s) ((t.mark B).cell u) = t.mult * B.mass * σ.real (s ∆ u) := by
  rw [(t.mark B).rdist_cell hs hu, PMeter.measureReal_apply _ (hs.symmDiff hu),
    v.rk_cell hb (hs.symmDiff hu), Sb.rk_bot, sub_zero]

theorem dist_cell_mono (hb : B.mass < t.width) (hcb : C ≤ B) (hs : MeasurableSet s) :
    rdist ((t.mark C).cell s) ((t.mark B).cell s) ≤ t.mult * (B.mass - C.mass) := by
  have := v.prob
  rw [rdist_of_le (v.mark_mono hcb hb s), v.rk_cell hb hs,
    v.rk_cell ((mass_mono hcb).trans_lt hb) hs, ← sub_mul, ← mul_sub]
  exact mul_le_of_le_one_right
    (mul_nonneg v.mult_pos.le (sub_nonneg.mpr (mass_mono hcb))) measureReal_le_one

theorem offer_move (hb : B.mass < t.width) (hs : MeasurableSet s) (hu : MeasurableSet u)
    (h : t.Offer B s ε c) :
    t.Offer B u (ε + t.mult * B.mass * σ.real (s ∆ u)) c := by
  obtain ⟨V,hv,d,p⟩ := h
  refine ⟨V,hv,(rdist_triangle ..).trans (add_le_add d ?_),p⟩
  exact (v.dist_cell hb hs hu).le

theorem offer_enlarge (hb : B.mass < t.width) (hcb : C ≤ B) (hs : MeasurableSet s)
    (h : t.Offer C s ε c) :
    t.Offer B s (ε + t.mult * (B.mass - C.mass)) c := by
  obtain ⟨V,hv,d,p⟩ := h
  exact ⟨V,hv.trans (v.mono hcb hb.le), (rdist_triangle ..).trans
    (add_le_add d (v.dist_cell_mono hb hcb hs)),p⟩

end SlotTape.Valid
end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
