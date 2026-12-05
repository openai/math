module

public import OAI.Yamabe.Surgery.Hardy.SignTest
import OAI.Yamabe.Surgery.BlockPoint.SmoothStructure
import OAI.Yamabe.Surgery.BlockPoint.SeamStep
import OAI.Yamabe.Surgery.BlockPoint.AreaStep
import OAI.Yamabe.Manifolds.AtlasLocalDifferential
import OAI.Yamabe.Manifolds.Alternating.Basic
import OAI.Yamabe.Manifolds.ProductModel

namespace OAI

/-!
# Opposite seam bridges

Through the exceptional corner we can move between the blocks at
moderate metric cost in two ways: with a sign flip or without. Use
both seam bands:

* false → true at 2→7, without flip;
* true → false at k→5, with flip.

In each case use paths starting just on the seam and running normally
to it; we can vary that start point in a three-dimensional region of
fixed coordinate volume. Use the ribbon measure calculation for both
blocks (the change of seam parameters preserves measure).
-/

set_option autoImplicit false

noncomputable section
namespace Yamabe.Surgery.Hardy

open Set Filter Topology MeasureTheory
open Manifolds Monopole
open scoped Yamabe.NormedInstances

open BlockPoint Localization.Propagation
open Klein (width)

/-! ## Rays into the two sectors -/

def site (b : Bool) : Sector := ⟨⟨b,2⟩,2⟩

theorem exceptional_fan (b : Bool) : (site b).fan = 4 := by cases b <;> rfl

theorem exceptional_next (b : Bool) : (site b).next = site (!b) := by cases b <;> rfl

/-- Radial paths in either momentum direction (second if i=true). -/
def ray (i : Bool) (z : Params) (t : ℝ) : CornerCoord := order i (pairCuffs (z,t))

theorem ray_regular (i : Bool) (z : Params) (t : ℝ) :
    SmoothAt 1 (ray i z) t ∧ diff (ray i z) t 1 = order i ((1,0),0) := by
  have ha : SmoothAt 1 (fun _ ↦ z.1) t := smoothAt_const
  have hb : SmoothAt 1 (fun _ ↦ z.2) t := smoothAt_const
  have hf := smoothAt_id.prodMk ha
  cases i
  · refine ⟨hf.prodMk hb, ?_⟩
    change diff (fun s ↦ ((id s,z.1),z.2)) t 1 = ((1,0),0)
    rw [diff_prodMk hf hb, diff_prodMk smoothAt_id ha, diff_id, diff_const, diff_const]
    rfl
  · refine ⟨hb.prodMk hf, ?_⟩
    change diff (fun s ↦ (z.2,(id s,z.1))) t 1 = (0,(1,0))
    rw [diff_prodMk hb hf, diff_prodMk smoothAt_id ha, diff_id, diff_const, diff_const]
    rfl

def patch (b : Bool) : CornerCoord → BlockPoint := sectorMap (site b)

def pathB (b i : Bool) : Params × ℝ → Pants × Pants :=
  pairPath (Pants.cuff 2) (b != i)

theorem pathB_eq (b i : Bool) (z : Params) (t : ℝ) :
    inc b (pathB b i (z,t)) = patch b (ray i z t) := by
  cases b <;> cases i <;> rfl

venues X E
variable [Boundaryless X] [CompactSpace X]

namespace TransferGeometry

variable (c : TransferGeometry X)

omit [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [Boundaryless X] [CompactSpace X] in
/-- The little corner avoids the slit (away even from the slit band
in the second pants of each reordered block). -/
theorem patch_domain (b : Bool) {z : CornerCoord}
    (h : z.1.1 ∈ Ico 0 c.r) (k : z.2.1 ∈ Ico 0 c.r) :
    SmoothAt 1 (patch b) z ∧ patch b z ∈ c.domain ∧
      (0 < z.1.1 → 0 < z.2.1 → patch b z ∈ interior c.domain) := by
  have w : |z.1.1| < width :=
    (abs_of_nonneg h.1).symm ▸ h.2.trans_le c.r_width
  have w' : |z.2.1| < width :=
    (abs_of_nonneg k.1).symm ▸ k.2.trans_le c.r_width
  refine ⟨?_, ?_⟩
  · exact (localDiffeomorphismAt_sectorMap (site b) (x := z) ⟨w,w'⟩).smoothAt.of_le le_top
  have hc : patch b z ∈ core :=
    ⟨(Pants.cuff_core 2 w).mpr h.1, (Pants.cuff_core 2 w').mpr k.1⟩
  have hd : patch b z ∈ c.domain := by
    refine ⟨hc, fun hw ↦ ?_⟩
    have ne {p : CuffCoords} (hp : |p.1| < width) :
        (Pants.cuff 2 p).depth 0 ≠ c.d := by
      intro he
      have hm : Pants.cuff 2 p ∈ Pants.band 0 :=
        he.trans_lt c.cut.height_mem.2
      exact disjoint_left.mp (Pants.disjoint_band 0 2 (by decide))
        hm (Pants.cuff_mem_band 2 hp)
    have hs := (c.cut.slit hc hw).1
    cases b
    · exact ne (p := z.2) w' hs
    · exact ne (p := z.1) w hs
  exact ⟨hd, fun h k ↦ c.mem_interior hd <| BlockPoint.mem_interior.mpr
    ⟨(Pants.cuff_interior 2 w).mpr h, (Pants.cuff_interior 2 w').mpr k⟩⟩

omit [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [Boundaryless X] [CompactSpace X] in
theorem ray_zero (b i : Bool) {z : Params} (h : z.2.1 ∈ Ioo 0 c.r) :
    SmoothAt 1 (patch b) (ray i z 0) ∧ patch b (ray i z 0) ∈ c.domain := by
  have h₀ : (0:ℝ) ∈ Ico 0 c.r := ⟨le_rfl, c.r_pos⟩
  have h' := Ioo_subset_Ico_self h
  have hp := c.patch_domain b (z := ray i z 0)
    (by cases i; exact h₀; exact h')
    (by cases i; exact h'; exact h₀)
  exact ⟨hp.1, hp.2.1⟩

omit [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [Boundaryless X] [CompactSpace X] in
theorem pull_patch {b : Bool} {z : CornerCoord}
    (hd : patch b z ∈ c.domain) (hp : SmoothAt 1 (patch b) z) (v) :
    Riemannian.pull c.q c.g (patch b z) (diff (patch b) z v) (diff (patch b) z v) =
      Riemannian.pull (c.q ∘ patch b) c.g z v v := by
  change _ = c.g ((c.q ∘ patch b) z) (diff (c.q ∘ patch b) z v)
    (diff (c.q ∘ patch b) z v)
  rw [diff_comp ((c.localDiffeomorphismAt hd).smoothAt.of_le le_top) hp]
  rfl

end TransferGeometry

namespace SignTestData

variable {c : TransferGeometry X} (u : SignTestData c)

def radial (b i : Bool) (z : Params) : ℝ → ℝ :=
  u.value ∘ patch b ∘ ray i z

omit [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [Boundaryless X] [CompactSpace X] in
theorem radial_positive (b i : Bool) {z : Params} (h : z.2.1 ∈ Ioo 0 c.r)
    {t} (ht : t ∈ Ioo 0 c.L) :
    patch b (ray i z t) ∈ c.domain ∧
    DifferentiableAt ℝ (u.radial b i z) t ∧
    (c.L * deriv (u.radial b i z) t)^2 ≤ c.A * u.energyDensity (patch b (ray i z t)) := by
  have ht' : t ∈ Ioo 0 c.r := ⟨ht.1, ht.2.trans_le c.short⟩
  have h₁ : (ray i z t).1.1 ∈ Ioo 0 c.r := by cases i; exact ht'; exact h
  have h₂ : (ray i z t).2.1 ∈ Ioo 0 c.r := by cases i; exact h; exact ht'
  obtain ⟨hp, hd, hi⟩ := c.patch_domain b (Ioo_subset_Ico_self h₁) (Ioo_subset_Ico_self h₂)
  obtain ⟨hr, dr⟩ := ray_regular i z t
  have hi := hi h₁.1 h₂.1
  have hs : SmoothAt 1 u.value ((patch b ∘ ray i z) t) := (u.regular hi).1
  have ha : SmoothAt 1 (u.radial b i z) t := hs.comp (hp.comp hr)
  refine ⟨hd, ha.contDiffAt.differentiableAt (by simp), ?_⟩
  rw [← fderiv_apply_one_eq_deriv, ← diff_selfModel, radial,
    diff_comp hs (hp.comp hr), diff_comp hp hr,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, dr]
  apply u.scaled hi
  rw [c.pull_patch hd hp]
  have hb := c.exceptional (site b) (exceptional_fan b) _ (Ioo_subset_Ico_self h₁) (Ioo_subset_Ico_self h₂)
  cases i
  · exact hb.1
  · exact hb.2

omit [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [Boundaryless X] [CompactSpace X] in
theorem radial_tendsto (b i : Bool) {z : Params} (h : z.2.1 ∈ Ioo 0 c.r) :
    Tendsto (u.radial b i z) (𝓝[>] 0) (𝓝 (u.radial b i z 0)) := by
  obtain ⟨hp, hd⟩ := c.ray_zero b i h
  suffices Tendsto (patch b ∘ ray i z) (𝓝[>] 0) (𝓝[c.domain] (patch b (ray i z 0))) from
    (u.continuous_value _ hd).tendsto.comp this
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨(hp.comp (ray_regular i z 0).1).continuousAt.continuousWithinAt, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT c.L_pos] with t ht using (u.radial_positive b i h ht).1

omit [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [Boundaryless X] [CompactSpace X] in
theorem side (b i : Bool) :
    GoodSide μ c.A c.L (u.value ∘ inc b) (u.energyDensity ∘ inc b)
      (distribution c.r) (pathB b i) (fun z ↦ u.radial b i z 0) := by
  have hm := carries_pairPath (carries_cuff (show c.L ≤ _ from c.short.trans c.r_width))
    (carries_cuff c.r_width) (b != i)
  refine ⟨hm.1, hm.2.trans ?_, ?_⟩
  · exact fun _ ↦ mul_le_mul_left (ENNReal.ofReal_le_ofReal c.inv_le) _
  filter_upwards [ae_distribution] with z h
  simp only [Function.comp_apply, pathB_eq]
  exact ⟨u.radial_tendsto b i h, fun _ ht ↦ (u.radial_positive b i h ht).2⟩

/-! ## Joining at the seams -/

omit [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [Boundaryless X] [CompactSpace X] in
theorem value_transform {x} (hx : x ∈ c.domain)
    {φ : BlockPoint → BlockPoint} (hy : φ x ∈ c.domain)
    (hφ : SmoothAt 1 φ x) (hgerm : blockMap ∘ φ =ᶠ[𝓝 x] blockMap)
    {σ : ℝ} (hs : σ = 1 ∨ σ = -1)
    (hp : Alternating.pull (diff φ x) (area (φ x)) = σ • area x) :
    u.value (φ x) = σ * u.value x := by
  have he : c.q ∘ φ =ᶠ[𝓝 x] c.q := hgerm.fun_comp c.ι
  have he0 : c.q (φ x) = c.q x := he.eq_of_nhds
  have hd : diff c.q x = diff c.q (φ x) ∘L diff φ x :=
    (diff_congr he).symm.trans (diff_comp ((c.localDiffeomorphismAt hy).smoothAt.of_le le_top) hφ)
  have hc : c.choice (φ x) = σ • c.choice x := by
    apply c.pull_injective hx
    rw [Alternating.pull_smul, c.pull_choice hx, hd, Alternating.pull_comp,
      c.pull_choice hy, hp]
  rw [u.value_eq hy, u.value_eq hx, reading, reading, he0, hc]
  rcases hs with rfl | rfl
  · rw [one_smul, one_mul]
  · rw [neg_one_smul, neg_one_mul]
    exact u.test.neg _ trivial _ (c.choice_mem hx)

def sign (b : Bool) : ℝ := if b then -1 else 1

theorem sign_int (b : Bool) : (site b).edge.sign = if b then -1 else 1 := by
  cases b <;> rfl

theorem turn_ray (b : Bool) (z : Params) :
    (site b).turn (ray false z 0) = ray true (across b z) 0 := by
  have h₁ : (site b).edge.twist (site b).cuff = 0 := by cases b <;> rfl
  have h₂ : (site b).edge.shift (site b).cuff = if b then 1/2 else 0 := by cases b <;> rfl
  rw [Sector.turn, sign_int, h₁, h₂]
  cases b <;> simp [ray, order, pairCuffs, across]

omit [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [Boundaryless X] [CompactSpace X] in
theorem radial_match (b : Bool) {z : Params} (h : z.2.1 ∈ Ioo 0 c.r) :
    u.radial (!b) true (across b z) 0 = sign b * u.radial b false z 0 := by
  have hs : sign b = ((site b).edge.sign : ℝ) := by
    rw [sign_int]
    cases b <;> simp [sign]
  have hp : (ray false z 0).1.1 = 0 := rfl
  have hq : |(ray false z 0).2.1| < Seam.rotLo :=
    (abs_of_pos h.1).trans_lt (h.2.trans_le c.rot)
  have hw : ray false z 0 ∈ CornerCoord.box width :=
    ⟨by rw [hp, abs_zero]; exact width_pos, abs_lt_width h c.r_width⟩
  have hf := (sectorMap_mem_firstFace (site b) _ hw).mpr ⟨rfl, hp, h.1.le⟩
  have hy := (c.ray_zero (!b) true (z := across b z)
    (by rw [across_snd]; exact h)).2

  let φ := step (site b).edge
  have he : φ (patch b (ray false z 0)) = patch (!b) (ray true (across b z) 0) := by
    have he := (step_sectorMap (site b) hp hq).self_of_nhds
    rw [turn_ray, exceptional_next] at he
    exact he
  simp only [radial, Function.comp_apply]
  rw [← he] at hy ⊢
  apply u.value_transform (c.ray_zero b false h).2 hy
  · exact (invLocalDiffeomorphismAt_step hf).smoothAt.of_le le_top
  · exact blockMap_step hf
  · cases b
    · exact .inl rfl
    · exact .inr rfl
  · rw [hs]
    exact area_pull_step_sector (site b) hp hq

omit [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [Boundaryless X] [CompactSpace X] in
theorem bridge (b : Bool) :
    GoodBridge μ c.A c.L
      (u.value ∘ inc b) (u.energyDensity ∘ inc b)
      (u.value ∘ inc (!b)) (u.energyDensity ∘ inc (!b)) (sign b) := by
  have := distribution_prob c.r_pos
  apply bridge_of_match (u.side b false) (u.side (!b) true) (mp_across b)
  filter_upwards [ae_distribution] with z hz using u.radial_match b hz

omit [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [Boundaryless X] [CompactSpace X] in
public theorem bridges :
    ∀ s : ℝ, s = 1 ∨ s = -1 →
      GoodBridge μ c.A c.L
        (u.value ∘ inc false) (u.energyDensity ∘ inc false)
        (u.value ∘ inc true) (u.energyDensity ∘ inc true) s := by
  rintro _ (rfl | rfl)
  · exact u.bridge false
  · exact bridge_symm (by norm_num) (u.bridge true)

end SignTestData
end Yamabe.Surgery.Hardy

end

end OAI
