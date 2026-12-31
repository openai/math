module

public import OAI.NumberTheory.Langlands.LatticeModifications.SweepBeacon
public import OAI.NumberTheory.Langlands.LatticeModifications.SaleBook.Listen

/-!
# Tight coverage via quantile scans
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Capsule

open Filter
open scoped Ac Topology
set_option autoImplicit false

universe u

variable [GenericKit.{0}]
  {I : Type u} {U : UFrame I}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {sites : I → Type}
  (c : Capsule C sites) (v : Viewport U)

lemma miss_le_iff (hv : c.Valid U) (y : ∀ i, Sb (c.bus v i)) (i x h δ) :
    (c.book hv v).miss y i x h ≤ δ ↔
      c.rainCost i (v.W i) (y i) x (v.width i * h) ≤ v.width i * δ := by
  rw [SaleBook.miss_le,rainCost,div_le_iff₀ (c.mass_pos i), mul_comm (v.width i) δ,mul_assoc]
  rfl

noncomputable def listener (hv : c.Valid U) {H : ℝ} (hH : 0 < H) (p : Filter ℝ)
    (hp : p ≤ 𝓝[>] 0) :
    (c.book hv v).Listener p (c.scope v H) Set.univ H where
  read y α i := (α, y i)
  test y m hm := by
    filter_upwards [hp (Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/4))] with α ha
    exact (hm α ha).mono fun i hi => hi (y i)
  listens y _ _ h hh ε he := by
    filter_upwards [hp (Ioc_mem_nhdsGT (div_pos he hH))] with α ha

    refine ⟨ε * α, mul_pos he ha.1, ?_⟩
    filter_upwards [v.wide H] with i hw x _
    change (_ → h - ε ≤ c.scan i _ _ _ _ x / v.width i) ∧
      (h + ε ≤ c.scan i _ _ _ _ x / v.width i → _)
    have hp := v.width_pos i
    have hh' : v.width i * h ∈ Set.Icc 0 (v.width i * H) :=
      ⟨mul_nonneg hp.le hh.1,mul_le_mul_of_nonneg_left hh.2 hp.le⟩
    have H' := mul_nonneg hp.le hH.le
    rw [miss_le_iff,miss_le_iff,le_div_iff₀' hp,le_div_iff₀' hp]
    constructor
    · intro e
      rw [mul_sub]
      exact le_trans (sub_le_sub_left ((div_le_iff₀ ha.1).mpr (by rwa [mul_assoc])) _) <|
        c.scan_lower H' hw ha.1 hh'
    · intro e
      refine (c.scan_test H' hw ha.1 hh'.1
        ((mul_lt_mul_of_pos_left (lt_add_of_pos_right _ he) hp).trans_le e)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((le_div_iff₀' hH).mp ha.2) hp.le

lemma fits_scan (hv : c.Valid U) {H : ℝ} (hH : 0 < H) (p : Filter ℝ)
    [p.NeBot] (hp : p ≤ 𝓝[>] 0) (y : ∀ i, Sb (c.bus v i)) (s) {h : ℝ}
    (hh : h ∈ Set.Icc 0 H) :
    (c.book hv v).Fits y s h ↔
      ∀ b < h, ∀ᶠ α in p, ∀ᶠ i in U.f, ∀ x, ⟨i, x⟩ ∈ s →
        b ≤ c.scan i (v.W i) (v.width i * H) α (y i) x / v.width i :=
  (c.listener v hv hH p hp).fits_iff (c.book hv v) y (Set.subset_univ _) hh
omit [GenericKit] in
lemma beaconAPI : BeaconAPI.{u} :=
  ⟨fun c v hv a _ hH => (c.listener v hv hH _ le_rfl).exists_reads a hH.le⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Capsule

