module

public import OAI.Yamabe.LowerBound.IdealTriangle.Coordinates
import OAI.Yamabe.LowerBound.IdealTriangle.KleinDisk
import OAI.Yamabe.Manifolds.AtlasLocalCharts

/-!
The triangle parametrization is injective off the three cuff edges of the panel.
-/

namespace OAI

namespace Yamabe.LowerBound.IdealTriangle
open Set Filter Topology
open Yamabe.Surgery.Klein Yamabe.Manifolds

local notation "B" => ℝ × ℝ

variable {f : B → B} {x : B}

private theorem core_germ (b : PanelParametrization f) (hx : x ∈ panelCore) :
    ∀ᶠ z in 𝓝 x, (z ∈ hex → z ∈ panelCore) ∧
      (z ∈ panelCore ↔ ∀ i, 0 ≤ barycentric i (f z)) := by
  have hq : ∀ᶠ z in 𝓝 x, ∀ i, q i z < 1 :=
    eventually_all.mpr fun i =>
      ((continuous_q i).tendsto x).eventually (eventually_lt_nhds (hx i).2)
  filter_upwards [hq, eventually_all.mpr (b.preserves_side hx)] with z hz hs
  refine ⟨fun h i => ⟨(abs_le.mp (h i)).1, hz i⟩, forall_congr' fun i => ?_⟩
  rw [and_iff_left (hz i), ← sign_nonneg_iff, hs i, sign_nonneg_iff]
  exact neg_le_iff_add_nonneg'

private def collisions (f : B → B) : Set (hex × hex) :=
  {p | p.1.val ∈ panelCore ∧ p.2.val ∈ panelCore ∧
    p.1.val ≠ p.2.val ∧ f p.1 = f p.2}

private theorem open_fst (b : PanelParametrization f) : IsOpen (Prod.fst '' collisions f) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨⟨x, y⟩, ⟨hx, hy, hne, he⟩, rfl⟩
  -- Lift f(x') at y to continue the collision.
  change f x = f y at he
  obtain ⟨g, hg⟩ := b.localDiffeomorphismAt hy
  let lift (z : hex) := g (f z)
  have tx := continuous_subtype_val.tendsto x
  have t_fx : Tendsto (fun z : hex => f z) (𝓝 x) (𝓝 (f y)) :=
    he ▸ (b.localDiffeomorphismAt hx).continuousAt.tendsto.comp tx
  have ty : Tendsto lift (𝓝 x) (𝓝 y.val) := hg.inv_tendsto.comp t_fx
  have hne' : ∀ᶠ z in 𝓝 x, z.val ≠ lift z :=
    (tx.prodMk_nhds ty) ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hne)
  apply eventually_mem_set.mp
  filter_upwards [hne', t_fx.eventually hg.right, tx.eventually (core_germ b hx),
    ty.eventually (core_germ b hy)] with z hn hz hx' hy'
  change f (lift z) = f z at hz
  have hz' := hx'.1 z.prop
  have hl : lift z ∈ panelCore := by rwa [hy'.2, hz, ← hx'.2]
  exact ⟨(z, ⟨_, panelCore_subset hl⟩), ⟨hz', hl, hn, hz.symm⟩, rfl⟩

private def LocalLeftInverse (f g : B → B) (x : B) : Prop :=
  ∀ᶠ z in 𝓝 x, z ∈ panelCore → g (f z) = z

-- Near any point on an omitted edge, the same formula reads core
-- points back. (The formula need not extend continuously to the vertex.)
private theorem edge_or_core (b : PanelParametrization f) (hx : x ∈ hex) :
    ContinuousAt f x ∧
      (x ∈ panelCore ∨ ∃ i, f x = vertex i ∧ LocalLeftInverse f (fromCuff i ∘ cuspCoordinates i) x) := by
  by_cases h : ∀ i, q i x ≠ 1
  · have hc : x ∈ panelCore := fun i =>
      ⟨(abs_le.mp (hx i)).1, (abs_le.mp (hx i)).2.lt_of_ne (h i)⟩
    exact ⟨(b.localDiffeomorphismAt hc).continuousAt, Or.inl hc⟩
  push Not at h
  obtain ⟨i, hi⟩ := h
  have hd := (hex_subset_half hx).1.1
  have hz := (toCuff_zero i hd).mpr hi
  obtain ⟨r, hr, hc⟩ := b.cuff
  have he := hc i hx (hz.trans_lt hr)
  refine ⟨?_, Or.inr ⟨i, he.eq_of_nhds.trans (fromCuspCoordinates_zero _ hz), ?_⟩⟩
  · exact ((contDiff_fromCuspCoordinates i).continuous.continuousAt.comp
      (contDiffAt_toCuff i hd).continuousAt).congr he.symm
  · filter_upwards [he] with z hez hcore
    rw [hez, Function.comp_apply, Function.comp_apply, cuspCoordinates_fromCuspCoordinates i (cuffRadius_pos hcore i),
      fromCuff_toCuff i (panelCore_subset_chartDomain hcore)]

private theorem closed_pairs (b : PanelParametrization f) : IsClosed (collisions f) := by
  apply isClosed_iff_frequently.mpr
  rintro ⟨x, y⟩ h
  obtain ⟨cx, hx⟩ := edge_or_core b x.prop
  obtain ⟨cy, hy⟩ := edge_or_core b y.prop
  have tx := (continuous_subtype_val.comp continuous_fst).tendsto (x, y)
  have ty := (continuous_subtype_val.comp continuous_snd).tendsto (x, y)
  have he : f x = f y := tendsto_nhds_unique_of_frequently_eq
    (cx.tendsto.comp tx) (cy.tendsto.comp ty) (h.mono fun _ hp => hp.2.2.2)
  -- No common decoder is possible near this pair.
  have impossible {g : B → B} (dx : LocalLeftInverse f g x) (dy : LocalLeftInverse f g y) : False := by
    apply h
    filter_upwards [tx.eventually dx, ty.eventually dy] with p hx' hy'
    rintro ⟨hu, hv, hne, he'⟩
    exact hne ((hx' hu).symm.trans ((congrArg g he').trans (hy' hv)))
  rcases hx with hx | ⟨i, hxi, dx⟩ <;> rcases hy with hy | ⟨j, hyj, dy⟩
  · refine ⟨hx, hy, fun heq => ?_, he⟩
    obtain ⟨g, hg⟩ := b.localDiffeomorphismAt hx
    have dx : LocalLeftInverse f g x := hg.left.mono fun _ hz _ => hz
    exact impossible dx (heq ▸ dx)
  · exact (vertex_notMem j ((he.trans hyj) ▸ b.mem_kleinDisk hx)).elim
  · exact (vertex_notMem i ((he.symm.trans hxi) ▸ b.mem_kleinDisk hy)).elim
  · obtain rfl := vertex_injective (hxi.symm.trans (he.trans hyj))
    exact (impossible dx dy).elim

/-- The ideal triangle parametrization is one-to-one on the old hexagon
excluding the three cuff edges. -/
public theorem PanelParametrization.injOn (b : PanelParametrization f) : InjOn f panelCore := by
  have := isCompact_iff_compactSpace.mp isCompact_hex
  have := isPreconnected_iff_preconnectedSpace.mp convex_hex.isPreconnected
  have hc : IsClopen (Prod.fst '' collisions f) :=
    ⟨((closed_pairs b).isCompact.image continuous_fst).isClosed, open_fst b⟩
  intro x hx y hy he
  by_contra hne
  -- The collision locus would fill the hexagon.
  have hu := hc.eq_univ (Nonempty.image Prod.fst
    ⟨(⟨_, panelCore_subset hx⟩, ⟨_, panelCore_subset hy⟩), hx, hy, hne, he⟩)
  have hz : fromCuff 0 (0, 0) ∈ hex :=
    (fromCuff_mem_hex 0 width_pos).mpr ⟨le_rfl, by norm_num⟩
  obtain ⟨p, hp, he'⟩ : (⟨_, hz⟩ : hex) ∈ Prod.fst '' collisions f := hu.symm ▸ mem_univ _
  have h := cuffRadius_pos hp.1 0
  rw [he', toCuff_fromCuff] at h
  exact lt_irrefl _ h

end Yamabe.LowerBound.IdealTriangle

end OAI
