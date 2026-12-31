module

public import OAI.NumberTheory.Langlands.DG.DGSeq
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Scan
public import OAI.NumberTheory.Langlands.Probe.Through.CheapBpf
public import OAI.NumberTheory.Langlands.Price.MassDef
import OAI.NumberTheory.Langlands.MassBasic

/-!
# Planning a scan within the error budget
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open _root_.CategoryTheory DG

open Filter Topology

structure Ramp (ι : Type) where
  floor : ι → ℚ
  slope : ℚ
  up : 0 < slope

namespace Ramp

variable {ι : Type} (r : Ramp ι)

def ceiling (i : ι) : ℚ := r.floor i + 3 * r.slope

lemma floor_le : r.floor ≤ r.ceiling := fun _ =>
  le_add_of_nonneg_right (mul_nonneg (by norm_num) r.up.le)

def factor [Fintype ι] (d : ι → ℕ) (g : ℚ) :=
  Probe.Through.cost d r.floor r.ceiling (r.slope * g) Finset.univ

end Ramp

variable {ι : Type} {m : ℤ}

structure Run (ι : Type) (m : ℤ) extends Scan m, Ramp ι where
  p : ℝ
  cap : ℝ

namespace Run
variable (r : Run ι m)

def θ (s : ℕ) := r.p + (r.offset s : ℝ)
def center (s : ℕ) (i : ι) := r.floor i + r.slope * (1 - r.offset s)

lemma p_lt (s : ℕ) : r.p < r.θ s := lt_add_of_pos_right _ (by exact_mod_cast r.pos s)

lemma θ_anti : StrictAnti r.θ :=
  fun _ _ h => by unfold θ; gcongr; exact r.dec h

lemma θ_last : Tendsto (r.θ ∘ r.last) atTop (𝓝 r.p) := by
  have t : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop)
  simpa [Function.comp_def, θ, r.offset_last] using t.const_add r.p

lemma floor_lt (s : ℕ) (i : ι) : r.floor i < r.center s i :=
  lt_add_of_pos_right _ (mul_pos r.up (sub_pos.mpr (r.bound s)))

lemma center_gap (s t : ℕ) (i : ι) :
    r.center s i + r.slope * (r.offset s - r.offset t) = r.center t i := by
  unfold center
  ring

lemma center_strict (i : ι) : StrictMono (fun s => r.center s i) :=
  fun s t h => (lt_add_of_pos_right _ (mul_pos r.up (sub_pos.mpr (r.dec h)))).trans_eq
    (r.center_gap s t i)

lemma center_lt (s : ℕ) (i : ι) : r.center s i < r.floor i + r.slope := by
  unfold center
  linarith [mul_pos r.up (r.pos s)]

lemma center_le (s : ℕ) : r.center s ≤ r.ceiling := fun i =>
  (r.center_lt s i).le.trans (by unfold Ramp.ceiling; linarith [r.up])

variable {D : DGCat.{0}} [Stable D] [Fintype ι]
variable (d : ι → ℕ) (P : Price D.triCat)

def Tax (Y : Diag seq D) : Prop :=
  ∀ s, r.degree (s+1) ≤ m →
    IsIso (Y.step s) ∧
    r.factor d (r.offset s - r.offset (s+1)) * r.err s +
      r.cap * P.mass (P.piece (r.θ (s+1)) (r.θ s) (Y.ob (s+1))) ≤ r.err (s+1)

private lemma narrow (hr : P.Regular) (p C : ℝ) (X : D.triCat) (x hi : ℚ) (lt : x < hi)
    (ε : ℝ) (he : 0 < ε) :
    ∃ y, x < y ∧ y < hi ∧ C * P.mass (P.piece (p+x) (p+(y:ℚ)) X) ≤ ε := by
  have t : Tendsto (fun y : ℚ => p + (y:ℝ)) (𝓝[>] x) (𝓝[≥] (p+x)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((Rat.continuous_coe_real.continuousAt).const_add p).mono_left nhdsWithin_le_nhds)
      (by
        filter_upwards [self_mem_nhdsWithin] with y (hy : x < y)
        change p + (x:ℝ) ≤ p + y
        gcongr)
  have u := (((hr X (p+x)).tendsto.comp t).sub
    (tendsto_const_nhds (x := P.mass (P.lower (p+x) X)))).const_mul C
  rw [sub_self, mul_zero] at u
  obtain ⟨y, (hy : x < y), h, hy'⟩ := ((show ∀ᶠ y in 𝓝[>] x, x < y from self_mem_nhdsWithin).and ((u.eventually
    (gt_mem_nhds he)).and (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds lt)))).exists
  exact ⟨y,hy,hy',by rw [P.mass_piece (by gcongr)]; exact h.le⟩

/-- Choose the schedule in advance, using only the input objects. -/
theorem plan (hr : P.Regular) (r : Ramp ι) (m : ℤ) (p C : ℝ) (X : ℕ → D.Obj) :
    ∃ a : Scan m, ∀ Y : Diag seq D,
      (∀ s : ℕ, Nonempty (Y.ob s ≅ X (a.block s))) →
      (∀ s, a.block s = a.block (s+1) → IsIso (Y.step s)) →
      Tax ⟨a,r,p,C⟩ d P Y := by
  obtain ⟨a,h⟩ := Scan.exists_within m (r.factor d)
    (fun n x y => C * P.mass (P.piece (p+x) (p+y) (X n)))
    (fun _ _ => lt_of_lt_of_le zero_lt_one (Probe.Through.cost_one ..))
    (fun n => narrow P hr p C (X n))
  refine ⟨a,fun Y e t s next => ⟨t s (a.step next).2,?_⟩⟩
  rw [P.mass_iso ((P.piece_iso _ _ (e _).some).some)]
  exact h s next

end Run

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
