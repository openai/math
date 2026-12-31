module

public import OAI.NumberTheory.Langlands.LatticeModifications.EagleLow
public import OAI.NumberTheory.Langlands.LatticeModifications.CrownSignet
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.PanelGap
import OAI.NumberTheory.Langlands.LatticeModifications.CollarAssemble

/-!
# Input path to peak geometry

Unary actual diadem at one ordinary spire. Gear:

* A fan; available for rational spire speeds.
* Horizontal fee overhead meeting explicit componentwise panel tests.
  We need payment rate positive; downstream users may wish to choose
  a particular rate for non-geometric reasons.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall ClockData Filter _root_.Topology

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
variable {p : Nat.Primes} {l : S.Scope p}

namespace Spire

variable (s : Spire l)

def gap (v : S.clock.Jump → ℝ) (i : S.clock.Panel) : ℝ :=
  panelGap p (S.clock.span v ∘ (s.q.arr false).panelEquiv)
    ((s.q.arr false).panelEquiv.symm i)

lemma gap_pos {v} (h : s.band v) (i) : 0 < s.gap v i :=
  InBand.panelGap_pos h _

lemma gap_smul (v) (t : ℝ) (i) : s.gap (t • v) i = t * s.gap v i := by
  unfold gap
  rw [map_smul]
  exact panelGap_smul _ _ _

abbrev Neutral := ∀ d, s.q.Balanced d

abbrev rise (n : s.Neutral) := Rise.single _ n
abbrev stamps (n : s.Neutral) : (s.rise n).Tags := fun _ => s.q.tag

end Spire

variable {s : Spire l}

structure PeakRent.Valid (r : PeakRent s) : Prop where
  rate : 0 < r.k
  band : s.band r.v
  gap (i) : 2 ≤ s.w i * s.gap r.v i

/-- Any interior ray clears overhead. -/
lemma PeakRent.eventually_valid (hs : s.Sane)
    {v} (h : s.band v) {k} (hk : 0 < k) :
    ∀ᶠ t : ℝ in atTop, (mk (t • v) k : PeakRent s).Valid := by
  have : ∀ᶠ t in atTop, ∀ i, 2 ≤ t * (s.w i * s.gap v i) :=
    eventually_all.mpr fun i =>
      (tendsto_id.atTop_mul_const (mul_pos (hs.native.pos i) (s.gap_pos h i))).eventually
        (eventually_ge_atTop _)
  filter_upwards [eventually_gt_atTop 0, this] with t ht e
  refine ⟨hk, ?_, ?_⟩
  · change s.band (t • v)
    unfold Spire.band at *
    rw [map_smul]
    exact h.smul ht
  · intro i
    change 2 ≤ _ * s.gap (t • v) i
    rw [s.gap_smul, mul_left_comm]
    exact e i

structure EaglePath (s : Spire l) where
  neutral : s.Neutral
  D : Diadem (s.rise neutral)
  fan : Fan (s.q.oneShape false (neutral false))
  rent : PeakRent s

namespace EaglePath

variable (t : EaglePath s)

abbrev rise := s.rise t.neutral
abbrev stamps := s.stamps t.neutral
abbrev air : Airspace s := ⟨t.neutral false,t.fan,t.D.stamp.t⟩

structure Valid : Prop where
  air : t.air.Valid
  fits : t.D.Fits t.stamps
  rent : t.rent.Valid

lemma dim : t.air.shape.dim = S.clock.totalDim := by
  have h : t.air.shape.dim = _ := t.rise.dim t.rise.base
  simpa using h

lemma rankOne : t.air.shape.RankOne :=
  t.rise.rankOne t.rise.base

variable {t}

lemma Valid.ordinary (h : t.Valid) : t.rise.Ordinary :=
  fun _ => h.air.sane.ordinary

lemma Valid.active (h : t.Valid) :
    t.D.A.Active t.air.scene t.air.t :=
  t.D.stamp.active t.rise t.rise.base _ t.stamps h.fits

lemma Valid.season (h : t.Valid) {n} (hn : t.fan.P ≤ n) :
    (t.air.season n).Active t.D.A.T t.D.A.N :=
  ⟨h.air.nonzero,h.air.small,h.active.compatible,hn⟩

/-- Providing the last piece of data, when speeds are rational. -/
lemma exists_path (hs : s.Sane) (rat : ∀ i, ∃ q : ℚ, (q:ℝ) = s.w i)
    {n : s.Neutral} {D : Diadem (s.rise n)} (h : D.Fits (s.stamps n))
    {r : PeakRent s} (hr : r.Valid) :
    ∃ f, (mk n D f r).Valid := by
  let w : (s.q.oneShape false (n false)).Depths :=
    fun _ => (s.q.arr false).boxSpeed p s.w
  obtain ⟨f,hf⟩ := exists_fan w
    (fun _ => (s.q.arr false).boxSpeed_fast p.2.pos hs.native)
    (fun _ => (s.q.arr false).boxSpeed_rat p rat)
  refine ⟨f, ⟨hs,D.stamp.nonzero,D.stamp.small,?_⟩, h, hr⟩
  intro v
  exact (div_eq_iff (by change (f.W : ℝ) ≠ 0; positivity)).mpr (hf () v)

end EaglePath

end OAI.NumberTheory.Langlands.LatticeModifications
