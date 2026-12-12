module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.VolumeBounds
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Sector
-- Reuse Archimedean cut, of_cut, scene_supp and block (private; price-independent).
import all OAI.NumberTheory.Transcendence.Schanuel.Presentation.Sector

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights
variable [HasFullValueGroup]

/-!
# Volume of generators with tagged sectors

When the matrix support separates the sectors at every site, the volume
decomposes as their sum with an entropy correction.

Nonarchimedean analogue of
`OAI.NumberTheory.Transcendence.Schanuel.Presentation.Sector`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Tensor Tensor.Flat ThermalPrice Filter Topology Function
open scoped Classical

def ValuedVolumeData.band (b : ValuedVolumeData) (s : Finset ℝ) (h : ℝ) : ℝ :=
  width (insert (b.hub h) (s.image wall))

namespace ValuedVolumeData

variable (b : ValuedVolumeData) {s : Finset ℝ} (hs : s.Nonempty)
include hs

lemma band_pos {h : ℝ} (hh : 0 < h) : 0 < b.band s h := by
  have : 0 ≤ width (s.image wall) := width_wall_nonneg
  rw [band, hub, width_insert_wall hs, Side.dist_hub_wall]
  positivity

lemma tends_band_gap :
    Tendsto (fun h => b.band s h - h) atTop (𝓝 (width (s.image wall) / 2)) := by
  exact b.side.tends_hub_width hs

lemma tends_band : Tendsto (b.band s) atTop atTop := by
  have ht : Tendsto (fun h : ℝ => h) atTop atTop :=
    tendsto_id
  simpa only [sub_add_cancel] using (b.tends_band_gap hs).add_atTop ht

end ValuedVolumeData

namespace Gen

variable {X I : Type} {A : I → Type}

namespace Tagged

variable {g : Gen X} {s : Finset ℝ} {e : Sigma A ≃ X}
  (tag : g.Tagged s (fun x => (e.symm x).1))

private lemma cut_priceₚ [Finite X] [Nonempty X] (i : I) [Finite (A i)]
    (b : ValuedVolumeData) (h : ℝ) :
    b.price.ρ (g.portLayout.scene (b.hub h) X) (cut g e i) = (g.slice e i).faceₚ b h := by
  let f : A i × g.portLayout.port → X × g.portLayout.port :=
    Prod.map (fun x => e ⟨i,x⟩) id
  have hz (z) (hn : z ∉ Set.range f) : cut g e i z = 0 := by
    by_contra hh
    obtain ⟨rfl,_⟩ := of_cut hh
    exact hn ⟨((e.symm z.1).2, z.2), Prod.ext (e.apply_symm_apply _) rfl⟩
  rcases isEmpty_or_nonempty (A i) with he | hn
  · rw [face_emptyₚ, show cut g e i = 0 from funext fun z => hz z (by simp),
      NonarchimedeanPrice.zero]
  have he : vec (g.slice e i).mat = cut g e i ∘ f := by
    ext ⟨x,p⟩
    simp only [comp_apply, f, Prod.map_apply, id_eq, cut, Equiv.symm_apply_apply, ↓reduceIte]
    rfl
  rw [face_eqₚ, he]
  symm
  refine b.price.pull_eq ?_ ?_ _ hz
  · rintro _ _ _ ⟨r,t⟩
    exact ⟨fun h => congrArg (fun z => e ⟨i,z⟩) (r h), t⟩
  · exact Injective.prodMap (fun _ _ h => by simpa using e.injective h) injective_id

include tag

variable [Fintype I] [Fintype X] [∀ i, Fintype (A i)]

theorem faceₚ (b : ValuedVolumeData) {h : ℝ} (hh : 0 < h) :
    g.faceₚ b h ^ (b.band s h)⁻¹ =
      ∑ i, (g.slice e i).faceₚ b h ^ (b.band s h)⁻¹ := by
  rcases isEmpty_or_nonempty X with he | hn
  · have : ∀ i, IsEmpty (A i) := fun i => ⟨fun x => isEmptyElim (e ⟨i,x⟩)⟩
    simp [face_emptyₚ, Real.zero_rpow, (b.band_pos tag.nonempty hh).ne']
  have he : vec g.mat = ∑ i, cut g e i := by
    ext ⟨x,p⟩
    simp [vec, cut]
  rw [face_eqₚ, he, ValuedVolumeData.band,
    b.price.direct (block tag _) (by simp) (scene_supp tag _) (b.band_pos tag.nonempty hh)]
  simp only [cut_priceₚ]

theorem totalₚ (b : ValuedVolumeData) :
    g.totalₚ b = ∑ i, (g.slice e i).totalₚ b +
      width (s.image wall) / 2 * SumAsymptotics.income (fun i => Fintype.card (A i)) := by
  apply tendsto_nhds_unique (g.tends_totalₚ b)
  apply SumAsymptotics.tends (fun i => Nat.cast_nonneg _) _
    (fun i => (g.slice e i).tends_feeₚ b)
    (b.tends_band_gap tag.nonempty) (b.tends_band tag.nonempty)
  · refine (eventually_gt_atTop 0).mono (fun h hh => ?_)
    simp only [fee_massₚ _ _ _ (b.band_pos tag.nonempty hh)]
    exact tag.faceₚ b hh
  · rw [← Fintype.card_congr e, Fintype.card_sigma, Nat.cast_sum]

end Tagged

namespace Injection

variable [Fintype X] {g g' : Gen X} (u : Injection g g') (b : ValuedVolumeData)
include u

theorem faceₚ (h : ℝ) : g'.faceₚ b h = g.faceₚ b h := by
  rcases isEmpty_or_nonempty X with he | hn
  · rw [face_emptyₚ, face_emptyₚ]
  have e : vec g.mat = vec g'.mat ∘ Prod.map id u.map :=
    funext (fun _ => (u.eq _ _).symm)
  rw [face_eqₚ, face_eqₚ, e]
  symm
  refine b.price.pull_eq ?_ (injective_id.prodMap u.inj) _ ?_
  · rintro _ _ _ ⟨r,t⟩
    exact ⟨r, (PortLayout.bank_rel ..).mpr (fun y hy =>
      u.loc _ ((PortLayout.bank_rel ..).mp t y hy))⟩
  · rintro ⟨x,p⟩ hz
    exact u.zero x p (by rintro ⟨q,rfl⟩; exact hz ⟨(x,q), rfl⟩)

theorem feeₚ (h : ℝ) : g'.feeₚ b h = g.feeₚ b h := by
  rw [Gen.feeₚ, Gen.feeₚ, u.faceₚ]

theorem volₚ : g'.volₚ b = g.volₚ b := by simp only [Gen.volₚ, u.feeₚ]

theorem totalₚ : g'.totalₚ b = g.totalₚ b := by rw [Gen.totalₚ, Gen.totalₚ, u.volₚ]

end Injection

variable [Fintype I] [Nonempty I] (g : ∀ i, Gen (A i))

variable [∀ i, Fintype (A i)] (b : ValuedVolumeData)

theorem face_sigmaₚ {h : ℝ} (hh : 0 < h) :
    (sigma g).faceₚ b h ^ (b.band (tagSites g) h)⁻¹ =
      ∑ i, (g i).faceₚ b h ^ (b.band (tagSites g) h)⁻¹ := by
  rw [Tagged.faceₚ (e := Equiv.refl _) (tagged_sigma g) b hh]
  simp only [(injectSigma g _).faceₚ]

theorem total_sigmaₚ :
    (sigma g).totalₚ b = ∑ i, (g i).totalₚ b +
      width ((tagSites g).image wall) / 2 * SumAsymptotics.income (fun i => Fintype.card (A i)) := by
  rw [Tagged.totalₚ (e := Equiv.refl _) (tagged_sigma g)]
  simp only [(injectSigma g _).totalₚ]

theorem total_sigma_geₚ : ∑ i, (g i).totalₚ b ≤ (sigma g).totalₚ b := by
  rw [total_sigmaₚ]
  exact le_add_of_nonneg_right (mul_nonneg
    (div_nonneg width_wall_nonneg (by norm_num))
    (SumAsymptotics.income_nonneg (fun _ => Nat.cast_nonneg _)))

theorem total_sigma_leₚ {r : ℝ} (hr : ∀ i, (g i).portLayout.rad ≤ r) :
    (sigma g).totalₚ b ≤ ∑ i, (g i).totalₚ b +
      (∑ i, (Fintype.card (A i) : ℝ)) * r * Real.log (Fintype.card I) := by
  rw [total_sigmaₚ, mul_comm _ r, mul_assoc r]
  have hr0 : 0 ≤ r := le_trans (PortLayout.rad_nonneg _) (hr (Classical.ofNonempty))
  apply add_le_add_right
  refine mul_le_mul ?_ (SumAsymptotics.income_le (fun i => Nat.cast_nonneg _))
    (SumAsymptotics.income_nonneg (fun _ => Nat.cast_nonneg _)) hr0
  rw [div_le_iff₀ (by norm_num), mul_comm]
  apply width_wall_le_twice hr0
  intro y hy
  obtain ⟨i,hi⟩ := (PortLayout.mem_tagSites ..).mp hy
  exact ((g i).portLayout.le_rad hi).trans (hr i)

end Gen
end OAI.NumberTheory.Transcendence.Schanuel.Presentation
