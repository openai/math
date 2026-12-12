module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Amplification.IrregularSupply
public import OAI.NumberTheory.Transcendence.PeriodBounds.Amplification.Radius
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.HolomorphicApproximation

/-!
# Supply of axes; helper facts

* Fresh slots for any prescribed register in the radius of the supply
  (when infinitely many slots per type).
* Jet axes have polynomial dimension **uniformly**. They admit fresh
  slots on broad nooks (even using the convention of requiring uniform
  growth for slot choices).
* A supply supporting fresh jet axes keeps up.
* Also `Sidecar`: statement for disk approximation on these stocks.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel Circuit Presentation SurfaceEnergy JetCost Supply

variable {ι : Type} {b : ChargeScale ι}

/-- Fresh slots for any register in the nook. -/
theorem Nook.fresh [OperatorBounds] [Stabilize.{1,1}] {C : PriceSystem ι} {S : Mask (Safe C.mood)}
    (L : Nook C S) {I : L.D → Type 1} [∀ d, Infinite (I d)] (t : Tray L.reg I)
    {A} (h : L.Radius.ok A) :
    ∃ s : Tray L.reg I, t.Apart s ∧ s.reg = A := by
  obtain ⟨box, nd, e⟩ := Layout.exists_inside (L.cat.spans h) (Many.univ.minus t.slots)
  exact ⟨⟨A,box,nd⟩, Multiset.disjoint_left.mpr (fun a b => (e _ b).2 a), rfl⟩

namespace Supply

private lemma inv_le_param (i : ι) :
    (b.step i)⁻¹ ≤ param b.arch i := by
  rcases le_total ((b.step i)⁻¹) 1 with h|h
  · exact le_max_of_le_left h
  · exact le_max_of_le_right (le_self_pow₀ h (by decide : 2 ≠ 0))

theorem Slow.via {A : Safe b.arch} (hl : ∃ c, ∀ i, b.step i ≤ c * b.t i)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ i, A.dim i ≤ M / b.t i + 1) :
    Slow A := by
  obtain ⟨c, hc⟩ := hl
  refine ⟨1, M * |c| + 1, le_add_of_nonneg_left (by positivity), fun i => (h i).trans ?_⟩
  rw [pow_one, add_mul, one_mul, mul_assoc]
  refine add_le_add ?_ (le_max_left ..)
  rw [div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ hM
  apply le_trans _ (mul_le_mul_of_nonneg_left (inv_le_param i) (abs_nonneg c))
  rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (b.t_pos i) (b.step_pos i), one_mul]
  exact (hc i).trans (mul_le_mul_of_nonneg_right (le_abs_self c) (b.t_pos i).le)

/-- Dimension of the axis. -/
theorem jetAxis_dim (b : ChargeScale ι) (δ : ℝ) (i : ι) :
    (jetAxis b δ).dim i = (JetWidths.slice b.climate δ i).val := by
  change (Fintype.card (Fin (JetWidths.slice b.climate δ i).val) : ℝ) = _
  rw [Fintype.card_fin]

theorem Slow.axis (hl : ∃ c, ∀ i, b.step i ≤ c * b.t i)
    {δ : ℝ} (h : 0 ≤ δ) :
    Slow (jetAxis b δ) := by
  refine Slow.via hl h fun i => ?_
  rw [jetAxis_dim]
  change ((max 1 ⌈δ / b.t i⌉₊ : ℕ) : ℝ) ≤ _
  have h' := div_nonneg h (b.t_pos i).le
  rw [Nat.cast_max, Nat.cast_one]
  exact max_le (le_add_of_nonneg_left h') (Nat.ceil_lt_add_one h').le

theorem Slow.depth (hl : ∃ c, ∀ i, b.step i ≤ c * b.t i)
    {M : ℝ} (h : 0 ≤ M) :
    Slow ((pmodes b.climate (JetWidths.depth b.climate M)).toReg.safe b.arch) := by
  refine Slow.via hl h fun i => ?_
  change (Fintype.card (Fin (max 1 ⌊M / b.t i⌋₊)) : ℝ) ≤ _
  rw [Fintype.card_fin, Nat.cast_max, Nat.cast_one]
  have h' := div_nonneg h (b.t_pos i).le
  exact max_le (le_add_of_nonneg_left h') (le_add_of_le_of_nonneg (Nat.floor_le h') zero_le_one)

open Filter

/-- Supporting even eventually the dimensions of fresh slices implies the
KeepsUp property. -/
theorem keepsUp_of_slices {D : Type 1} {r : D → Safe b.arch} {I : D → Type 1}
    (fresh : ∀ s : Tray r I, ∃ t : Tray r I, s.Apart t ∧
      ∃ δ > 0, ∀ᶠ i in b.U, (jetAxis b δ).dim i ≤ t.reg.dim i) :
    Whole.KeepsUp b r I := by
  intro s
  obtain ⟨t,a,δ,e,q⟩ := fresh s
  obtain ⟨c,hc⟩ := b.bounded
  have hc' : 0 < max c 1 := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  refine ⟨t,a,δ / max c 1, div_pos e hc', ?_⟩
  filter_upwards [q] with i hi
  apply le_trans _ hi
  rw [← div_eq_mul_inv, div_div]
  apply le_trans (b := δ / b.t i)
  · exact div_le_div_of_nonneg_left e.le (b.t_pos i)
      (((b.t_le i).trans (hc i)).trans
        (mul_le_mul_of_nonneg_right (le_max_left ..) (b.step_pos i).le))
  rw [jetAxis_dim]
  change _ ≤ ((max 1 ⌈δ / b.t i⌉₊ : ℕ) : ℝ)
  rw [Nat.cast_max]
  exact (Nat.le_ceil _).trans (le_max_right ..)

end Supply
open Supply Filter ThermalPrice
variable [OperatorBounds] [Stabilize.{1,1}] {s : ι → Side} {p : ∀ i, Thermal (b.t i)}
  {S : Mask (Safe b.arch)} [Mask.Full S] (L : Nook (.arch b s p) S)

/-- Axis slots; on broad supplies, permitted literally. -/
theorem Nook.Broad.axis [L.Broad] {δ : ℝ} (h : 0 ≤ δ) :
    L.Radius.ok (jetAxis b δ) :=
  Broad.slow (Slow.axis (Mask.Full.lower (S := S)) h)

theorem Nook.Broad.axes [L.Broad] : HasAxes L.Radius :=
  fun _ h => ⟨_,axis L h.le,rfl⟩

omit [Mask.Full S] in
theorem Nook.funnel (h : HasAxes L.Radius) :
    DiskApproximationData s p S L.Radius where
  narrower := L.le
  axes := h
  admits x := by
    obtain ⟨y,rfl⟩ := L.onto _ x
    exact y.admits

end OAI.NumberTheory.Transcendence.PeriodBounds

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Whole
open Supply OAI.NumberTheory.Transcendence.Schanuel Circuit Presentation SurfaceEnergy JetCost ThermalPrice CAT ShiftedLattice Filter Topology

variable [InterpolationSystem] {ι : Type} {b : ChargeScale ι} {s : ι → Side} {p : ∀ i, Thermal (b.t i)}
  {S : Mask (Safe b.arch)} {L : Nook (.arch b s p) S}
  {I : L.D → Type 1} {A : Safe b.arch}

def Approximates {t : Tray L.reg I} (v : Vane s p (A ◇ t.reg))
    (f : ℂ → Whole (.arch b s p) L I A) (ε : ℝ) : Prop :=
  ∀ (z : ι → ℂ), Through z →
    Tendsto z b.U (𝓝 (limUnder b.U z)) ∧
    dist (place _ L t (v.out z)) (f (limUnder b.U z)) ≤ ε

structure SidecarLaw (t₀ : Tray L.reg I) (f : ℂ → Whole (.arch b s p) L I A) (ε : ℝ) : Prop where
  disk : ∃ (t : Tray L.reg I) (v : Vane s p (A ◇ t.reg)),
    t₀ ≤ t ∧ Approximates (t := t) v f ε
  strip (x : Whole (.arch b s p) L I A) {R} (h : ∀ z : Circle, Strip (f z) x R) :
    ∃ (t : Tray L.reg I) (v : Vane s p (A ◇ t.reg))
      (d : Hall (.arch b s p) (A ◇ t.reg)),
      t₀ ≤ t ∧ Approximates (t := t) v f ε ∧
      AmbientLattice.Good d.val ∧ (∃ c, Strip d (hallO _ _) c) ∧
      dist (place _ L t d) x ≤ ε ∧
      ∀ z, Through z → Strip (v.out z) d (R + ε)

/-- Disk approximation by holomorphic outputs of presentations,
on amplified registers. Uniform even along varying points of the disk.
Also with interleaving control relative to a given reference state.

The disk here is taken in unit-disk coordinates (closed disk). -/
class Sidecar : Prop where
  sky : InterpolationSystem
  law {ι : Type} {b : ChargeScale ι} {s : ι → Side} {p : ∀ i, Thermal (b.t i)}
    [InterpolationSystem] {S : Mask (Safe b.arch)} [Mask.Full S]
    {L : Nook (.arch b s p) S} (axes : HasAxes L.Radius)
    {I : L.D → Type 1} [∀ d, Infinite (I d)] {A : Safe b.arch}
    (t₀ : Tray L.reg I) {f : ℂ → Whole (.arch b s p) L I A}
    (h : WHolo f (Metric.closedBall 0 1)) {ε} (e : 0 < ε) :
    SidecarLaw t₀ f ε

end OAI.NumberTheory.Transcendence.PeriodBounds.Whole
