module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Antenna.Pocket.Figure
import OAI.NumberTheory.Langlands.LatticeModifications.Micro.Giant
import OAI.NumberTheory.Langlands.LatticeModifications.RecutLaw

/-!
# Precipitation

Filling near trays for a card. Near bank mass is fixed independently
of issuer width. Use false worker numbered 1 (far banks use worker
numbered 0).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point

open Terrain Supply Rates _root_.Filter _root_.Topology EN

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop} {b : Col} {f : Face} {t : Tuner}
  {D : Dress} {m : Micro}


namespace Precipitate

abbrev Drops (m : Micro) (r : ℝ) := {j : m.Recut // j.val < r}

def share (m : Micro) (r : ℝ) : ℝ := ∑ j : Drops m r, m.prob j.val

variable (c : Snowcard S) (client : Client b D)
  (hk : 1 < m.trunc) {r : ℝ} (hr : 0 < share m r)

private def tray (j : c.I) (hk : 1 < m.trunc) (hr : 0 < share m r) :
    Rates.Tray S.clock (D.shelf m) where
  Slot := Drops m r
  leaf _ := client.leaf ⟨1,hk⟩ false
  row z := (none, S.clock.reads (c.panel j), z.val)
  wt z := c.mass j / share m r * m.prob z.val
  wt_pos _ := mul_pos (div_pos j.prop hr) (m.prob_pos _)

private lemma mass (j) : (tray c client j hk hr).mass = c.mass j := by
  unfold Tray.mass
  change (∑ z : Drops m r, c.mass j / share m r * m.prob z.val) = _
  rw [← Finset.mul_sum]
  exact div_mul_cancel₀ _ hr.ne'

private lemma usage (j) (l row) :
    (tray c client j hk hr).usage l row ≤ c.mass j / share m r * m.prob row.2.2 := by
  let t := tray c client j hk hr
  unfold Tray.usage
  by_cases exists_slot : ∃ z, t.row z = row
  · obtain ⟨z,rfl⟩ := exists_slot
    rw [Finset.sum_eq_single z]
    · split
      · exact le_rfl
      · exact (t.wt_pos z).le
    · intro w _ h
      rw [ite_eq_right]
      exact fun q => h (Subtype.ext (congrArg (fun r => r.2.2) q.2))
    · simp
  · rw [Finset.sum_eq_zero]
    · exact (mul_pos (div_pos j.prop hr) (m.prob_pos _)).le
    · intro w _
      rw [ite_eq_right]
      exact fun q => exists_slot ⟨w,q.2⟩

private lemma share_pos (S : FieldSetup F) : 0 < Coal.share S.clock 1 := by
  unfold Coal.share
  have : (0:ℝ) < Fintype.card S.clock.Variant := Nat.cast_pos.mpr Fintype.card_pos
  positivity

-- `Coal.maxUsage_ge` (private), here specialized to the false worker 1.
open Real in
private lemma maxUsage (row : S.clock.WorkerRow m) :
    Coal.share S.clock 1 * D.W * m.prob row.2.2 ≤
      Rates.Tray.maxUsage (D.shelf m) (client.leaf ⟨1,hk⟩ false) row := by
  let w := client.chip
  let i : Fin m.trunc × Bool := (⟨1,hk⟩, false)
  have hf : ((2:ℝ)^(1+2:ℕ))⁻¹ ≤ m.frac i := by
    have pos : 0 < 1 - ((2:ℝ)^m.trunc)⁻¹ :=
      sub_pos.mpr (inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) m.trunc_pos.ne'))
    rw [Micro.frac, le_div_iff₀ pos]
    exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))
  calc
    _ ≤ S.clock.variantWidth w m i * m.prob _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      unfold ClockData.variantWidth Coal.share
      rw [← client.width, mul_comm, ← mul_div_assoc]
      gcongr
    _ ≤ S.clock.workerW w m i _ * m.workerAmp := by
      rw [← ClockData.workerW_width]
      exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr
        (neg_nonpos.mpr (m.recut_bounds row.2.2.2).1))
    _ ≤ _ := mul_le_mul_of_nonneg_right (m.le_wt (S.clock.workerW_pos ..)) m.workerAmp_pos.le

include hk hr

lemma curl (mass_budget : (∑ j : c.I, c.mass j) ≤ Coal.share S.clock 1 * D.W * share m r) :
    ∃ g : c.Curl D m, g.Ready client r := by
  refine ⟨⟨fun j => tray c client j hk hr⟩,
    fun _ _ => ⟨rfl,rfl⟩,?_,mass c client hk hr,fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl,
    fun _ z => ⟨(m.recut_bounds z.val.prop).1,z.prop.le⟩⟩
  intro l row
  by_cases e : client.leaf (m := m) ⟨1,hk⟩ false = l
  · subst l
    refine (Finset.sum_le_sum (fun j _ => usage c client hk hr j _ row)).trans ?_
    rw [← Finset.sum_mul, ← Finset.sum_div]
    exact le_trans (mul_le_mul_of_nonneg_right ((div_le_iff₀ hr).mpr mass_budget)
      (m.prob_pos _).le) (maxUsage client hk row)
  · rw [Finset.sum_eq_zero]
    · unfold Rates.Tray.maxUsage
      positivity
    · intro j _
      exact Finset.sum_eq_zero fun z _ => ite_eq_right fun h => e h.1

omit hk hr

def Plenty (r : ℝ) : Prop :=
  ∃ v > (0:ℝ), ∀ᶠ m in comap Micro.M atTop, 1 < m.trunc ∧ v ≤ share m r

lemma Plenty.stocked [GenericKit.{0}] (plenty : Plenty r)
    {a : Antenna S B b f t} {θ α μ} (p : a.Pocket θ α μ) :
    ∃ W₀ : ℝ, ∀ {D : Dress}, W₀ ≤ (D.W:ℝ) → ∀ client : Client b D, p.Stocked client r := by
  obtain ⟨v,hv,h⟩ := plenty
  refine ⟨p.L / v / Coal.share S.clock 1, ?_⟩
  intro D large client
  have sh := share_pos S
  filter_upwards [h] with m good c hc
  apply curl c client good.1 (hv.trans_le good.2)
  calc
    _ ≤ p.L := (p.stable c hc).2.1
    _ ≤ Coal.share S.clock 1 * D.W * v := (div_le_iff₀ hv).mp ((div_le_iff₀' sh).mp large)
    _ ≤ _ := mul_le_mul_of_nonneg_left good.2
      (mul_nonneg sh.le (by rw [← client.width]; positivity))

lemma share_eq (m : Micro) (r : ℝ) : share m r = 1 - m.recutTail r := by
  unfold Micro.recutTail
  rw [← m.sum_prob, ← Finset.sum_filter_add_sum_filter_not m.recuts (fun j => r ≤ j) m.prob,
    add_sub_cancel_left]
  simp only [not_le]
  refine Finset.sum_bij (fun z _ => z.val.val) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro z _
    exact Finset.mem_filter.mpr ⟨z.val.prop,z.prop⟩
  · exact fun _ _ _ _ h => Subtype.ext (Subtype.ext h)
  · intro j hj
    obtain ⟨hj,h⟩ := Finset.mem_filter.mp hj
    exact ⟨⟨⟨_,hj⟩,h⟩, Finset.mem_univ _, rfl⟩

lemma plenty {r : ℝ} (hr : 0 < r) : Plenty r := by
  obtain ⟨v,hv,hv'⟩ := exists_between
    (show 0 < 1 - Real.exp (-r/2) by rw [sub_pos, Real.exp_lt_one_iff]; linarith)
  refine ⟨v,hv,Micro.via_big fun U h => ?_⟩
  filter_upwards [h.trunc.eventually (eventually_gt_atTop 1),
    (h.recutTail hr.le).eventually
      (ge_mem_nhds (show Real.exp (-r/2) < 1-v by linarith))]
    with m hm hm'
  rw [share_eq]
  exact ⟨hm, le_sub_comm.mp hm'⟩

end Precipitate
end OAI.NumberTheory.Langlands.LatticeModifications.Point
