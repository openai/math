module

public import OAI.NumberTheory.Langlands.LatticeModifications.PointLease
import OAI.NumberTheory.Langlands.LatticeModifications.PointJob.JetLogic
import OAI.NumberTheory.Langlands.LatticeModifications.PointFull
import OAI.Combinatorics.Langlands.GapSup

/-!
# Comparing unary jets via containment of the runs

The runs may be different lease domains and use different price grids.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Lease

open Filter Topology
open scoped Ac

variable {I : Type}
variable [GenericKit.{0}] {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {sites : I → Type}
variable {c : Capsule C sites} {L M : Lease c} {U : UFrame I}
  {a x y : ℝ} {Y Z : ∀ i, Sb (gen _ (c.bundle i))}

lemma deep_scaled (hx : 0 < x) (hy : 0 < y)
    (h : ∀ᶠ i in U.f, ∀ᶠ d in atTop, L.area i d ⊆ M.area i ((x/y)*d))
    (z : M.job.Deep U y Z) :
    L.job.Deep U x Z := by
  have hxy : 0 < x/y := by positivity
  intro B hB ε hε
  filter_upwards [h, z B hB (ε/(x/y)) (by positivity)] with i hi hz
  filter_upwards [hi, (tendsto_id.const_mul_atTop hxy).eventually hz] with d hd hb S hS
  have a : M.job.Offers i ((x/y)*d) B S := ⟨hS.1.trans (Set.image_mono hd), hS.2⟩
  have s := hb S a
  rw [id_eq, show y * (x / y * d) = x * d by field_simp] at s
  exact s.trans_eq (by change _ = ε * M.job.unit i * d; field_simp)

variable [Serre.Available.{0}] [U.CI] {hc : c.Valid U}

lemma Settled.gap_scaled (s : L.Settled hc a) (hx : x ∈ Set.Ioo 0 a) (hy : 0 < y)
    (p : L.job.JetCert U x Y) (q : M.job.JetCert U y Z)
    (h : ∀ᶠ i in U.f, ∀ᶠ d in atTop, L.area i d ⊆ M.area i ((x/y)*d)) :
    Tendsto (fun i => gap (Y i) (Z i) / c.unit i) U.f (𝓝 0) := by
  have n := p.deep.near (deep_scaled hx.1 hy h q.deep) (s.full hx) (p.small (L.positive U))
  refine tendsto_order.mpr ⟨fun _ hb => .of_forall fun i =>
    hb.trans_le (div_nonneg (gap_nonneg ..) (c.unit_pos i).le), ?_⟩
  intro b hb
  filter_upwards [n _ (half_pos hb)] with i hi
  rw [zero_add] at hi
  exact ((div_le_iff₀ (c.unit_pos i)).mpr hi).trans_lt (half_lt_self hb)

end Lease

namespace Anchor

open CategoryTheory.Langlands Combinatorics.Langlands

open Filter Topology
open scoped Ac

section

variable {I : Type*} {l : Filter I} [GenericSeed.{0}] {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {A : ∀ i, FB (C i)} {Y Z : ∀ i, Sb (gen _ (A i))}
  {W u : I → ℝ}

lemma tendsto_red_rk {r : ℝ} (hw : ∀ᶠ i in l, 0 < W i)
    (h : Tendsto (fun i => rk (Y i) / u i) l (𝓝 r)) :
    Tendsto (fun i => rk (genRed (W i) (Y i)) / (u i * W i)) l (𝓝 r) := by
  refine h.congr' ?_
  filter_upwards [hw] with i hi
  rw [PointJob.weight _ hi.le, mul_comm (u i), mul_div_mul_left _ _ hi.ne']

lemma tendsto_red_gap (hu : ∀ᶠ i in l, 0 ≤ u i) (hw : ∀ᶠ i in l, 0 < W i)
    (h : Tendsto (fun i => gap (Y i) (Z i) / u i) l (𝓝 0)) :
    Tendsto (fun i => gap (genRed (W i) (Y i)) (genRed _ (Z i)) / (u i * W i)) l (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [hu, hw] with i hui hwi
    exact div_nonneg (gap_nonneg ..) (mul_nonneg hui hwi.le)
  · filter_upwards [hu, hw] with i hui hwi
    rw [mul_comm (u i), ← mul_div_mul_left (gap (Y i) _) _ hwi.ne']
    exact div_le_div_of_nonneg_right (PointJob.scaledGap _ _ hwi.le) (mul_nonneg hwi.le hui)

end

lemma tendsto_span_rdist {I α : Type*} {l : Filter I}
    {A : I → Type*} [∀ i, Lattice (A i)] [∀ i, OrderBot (A i)] [∀ i, Ranked (A i)]
    {u t : I → ℝ} (hu : ∀ᶠ i in l, 0 ≤ u i)
    {Y : ∀ i, A i} {Z : ∀ i, α → A i} {s : Finset α} {r : ℝ}
    (hy : Tendsto (fun i => rk (Y i) / u i) l (𝓝 r))
    (hz : ∀ a ∈ s, Tendsto (fun i => gap (Z i a) (Y i) / u i) l (𝓝 0))
    (ht : Tendsto t l (𝓝 r))
    (h : ∀ᶠ i in l, t i ≤ rk (s.sup (Z i)) / u i) :
    Tendsto (fun i => rdist (Y i) (s.sup (Z i)) / u i) l (𝓝 0) := by
  have g := ((tendsto_finsetSum s hz).const_mul 2).add (hy.sub ht)
  rw [Finset.sum_const_zero, mul_zero, sub_self, add_zero] at g
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds g ?_ ?_
  · filter_upwards [hu] with i hi
    exact div_nonneg (rdist_nonneg ..) hi
  · filter_upwards [hu, h] with i hui hi
    rw [← Finset.sum_div]
    have hle := div_le_div_of_nonneg_right (gap_sup_left s (Z i) (Y i)) hui
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hle (by norm_num))
      (sub_le_sub_left hi _))
    rw [rdist, gap, gap, inf_comm (Y i)]
    exact le_of_eq (by ring)

end Anchor
end OAI.NumberTheory.Langlands.LatticeModifications
