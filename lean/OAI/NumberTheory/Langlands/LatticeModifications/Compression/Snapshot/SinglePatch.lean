module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Placement
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Panel.PanelStep

/-!
# Short slope detection

The calibrated displacement persists through compression to high accuracy,
and the activation cost is small.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression
open EN

variable {ι B : Type} [Fintype ι] [AddCommGroup B] {M : Lab finiteKit}
  {D : ALab finiteKit} {H : Geo finiteKit} {m : Msg ι B M} {J : Mark ι B D}
  {b : Budget} {w T : ℝ} {x : State H D.lab}

namespace Snapshot

def stepError (b : Budget) : ℝ :=
  2 * radius b + wrap b + thermalC * (b.δ ^ (1 / 16:ℝ)) ^ 2

lemma tiny_stepError [RealAPI] [ThermalAPI] : Budget.Tiny stepError := by
  unfold stepError
  simp_rw [sq]
  exact ((tiny_radius.const_mul _).add tiny_wrap).add
    (((Budget.tiny_δ.rpow _).mul_right (Budget.tiny_δ.rpow _).tame).const_mul _
      (zero_le_one.trans one_le_thermalC))

def step (s : Snapshot ι B M) (m : Msg ι B M) (u : Smooth ι M) (j : ℤ) :
    Snapshot ι B M :=
  ⟨s.p.step m.σ j, s.A, ((s.msg m).step u j).m⟩

namespace Accurate
variable {s : Snapshot ι B M} (h : s.Accurate m J b) (hs : s.discrepancy m ≤ 3 * b.δ)
  {u : Smooth ι M} (hu : m.smooth = some u) (j : ℤ) (hj : |u.scale.step j| ≤ 1)
include h hs hu hj

lemma step : (s.step m u j).Accurate (m.step u j) J b where
  msg := h.msg.step ..
  mark := h.mark
  panel := h.panel.step hu j hj
  square := h.square
  box := h.box
  near := h.near
  dim := h.dim
  small := h.small
  close := by
    refine le_trans (b:=s.discrepancy m + b.δ) ?_ (by nlinarith [b.δ_pos, b.one])
    unfold discrepancy
    conv_rhs => rhs; rw [←(FinLaw.unif M).expect_const b.δ]
    rw [←FinLaw.expect_add]
    apply FinLaw.expect_mono
    intro v _
    let z := u.offset m.σ j v
    change ‖scaled m.σ ((s.corrected v).1 + z - s.A ((m.m v).1 + z))‖ ≤ _
    rw [map_add, add_sub_add_comm, ←neg_sub (s.A z), scaled_add, scaled_neg]
    refine (norm_add_le ..).trans (add_le_add le_rfl ?_)
    rw [norm_neg]
    exact (h.near z).trans (mul_le_of_le_one_right b.δ_pos.le
      ((Box.offset_le h.msg.pos u j v).trans hj))

variable [Subsingleton B] [RealAPI] [ReadAPI] [ReadingComparisonResults]
  (g : Good H w) (cap : Caps D x 0 T)
include g cap

lemma error :
    dist (s.p.b.translate H u T 0) (s.p.b.translate H u T j)
      ≤ dist (compress m J T x) (compress (m.step u j) J T x) +
        (2 * radius b + wrap b) * T * √w := by
  have h1 := h.near_target g cap
  have h2 := (h.step hs hu j hj).near_target g cap
  have h3 := h.panel.near_step hu j hj h.box g cap b.δ_pos.le
  have := cap.le
  have := b.δ_pos
  have hd : 0 ≤ dimCost ι := by unfold dimCost; positivity
  have h4 := h3.trans (le_trans (by gcongr;norm_num) (h.wrap_bound cap.le w))
  rw [dist_comm] at h1 h4
  rw [←h.panel.distance (x:=x) hu j]
  apply (dist_triangle ..).trans
  exact (add_le_add ((dist_triangle4 ..).trans (add_le_add (add_le_add h1
    (le_refl (dist (compress m J T x) _))) h2)) h4).trans (le_of_eq (by ring))
