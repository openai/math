module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.VolumeLimit

/-!
## Tagged sectors

Volume of a generator split into sectors adds up to a specific entropy
correction (MH §B1). This uses exact direct sum at finite hub: the
sectors must really be tagged at all sites. Here we detect tags simply
on the support of the matrix. We specialize to the convenient
`Gen.sigma` construction.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Tensor Tensor.Flat ThermalPrice Filter Topology Function
open scoped Classical

def VolumeData.band (b : VolumeData) (s : Finset ℝ) (h : ℝ) : ℝ :=
  width (insert (b.hub h) (s.image wall)) + b.t / 2

namespace VolumeData

variable (b : VolumeData) {s : Finset ℝ} (hs : s.Nonempty)
include hs

lemma band_pos (h : ℝ) : 0 < b.band s h :=
  add_pos_of_nonneg_of_pos (width_insert_wall_nonneg hs _) (half_pos b.tpos)

lemma tends_band_gap :
    Tendsto (fun h => b.band s h - (h + b.t / 2)) atTop (𝓝 (width (s.image wall) / 2)) := by
  simpa only [band, hub, add_sub_add_right_eq_sub] using b.side.tends_hub_width hs

lemma tends_band : Tendsto (b.band s) atTop atTop := by
  have ht : Tendsto (fun h => h + b.t / 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  simpa only [sub_add_cancel] using (b.tends_band_gap hs).add_atTop ht

end VolumeData

namespace Gen

variable {X I : Type} {A : I → Type}

/-- Labels for registering sectors. Tag separation only on actual support.
No dummy origin required among the tag sites. -/
structure Tagged (g : Gen X) (s : Finset ℝ) (label : X → I) : Prop where
  nonempty : s.Nonempty
  supp : g.portLayout.net.supp ⊆ s
  sep : ∀ y ∈ s, ∀ ⦃x x' p q⦄, g.portLayout.net.rel y p q →
    g.mat x p ≠ 0 → g.mat x' q ≠ 0 → label x = label x'

abbrev slice (g : Gen X) (e : Sigma A ≃ X) (i : I) : Gen (A i) :=
  g.rows (fun x => e ⟨i, x⟩) (fun _ _ h => by simpa using e.injective h)

namespace Tagged

variable {g : Gen X} {s : Finset ℝ} {e : Sigma A ≃ X}
  (tag : g.Tagged s (fun x => (e.symm x).1))

private def cut (g : Gen X) (e : Sigma A ≃ X) (i : I) (x : X × g.portLayout.port) : ℂ :=
  if (e.symm x.1).1 = i then g.mat x.1 x.2 else 0

private lemma of_cut {i : I} {x} (h : cut g e i x ≠ 0) :
    (e.symm x.1).1 = i ∧ g.mat x.1 x.2 ≠ 0 := by
  unfold cut at h
  split at h
  · exact ⟨‹_›, h⟩
  · exact False.elim (h rfl)

private lemma cut_price [Finite X] [Nonempty X] (i : I) [Finite (A i)]
    (b : VolumeData) (h : ℝ) :
    b.price.ρ (g.portLayout.scene (b.hub h) X) (cut g e i) = (g.slice e i).face b h := by
  let f : A i × g.portLayout.port → X × g.portLayout.port :=
    Prod.map (fun x => e ⟨i,x⟩) id
  have hz (z) (hn : z ∉ Set.range f) : cut g e i z = 0 := by
    by_contra hh
    obtain ⟨rfl,_⟩ := of_cut hh
    exact hn ⟨((e.symm z.1).2, z.2), Prod.ext (e.apply_symm_apply _) rfl⟩
  rcases isEmpty_or_nonempty (A i) with he | hn
  · rw [face_empty, show cut g e i = 0 from funext fun z => hz z (by simp),
      Thermal.zero]
  have he : vec (g.slice e i).mat = cut g e i ∘ f := by
    ext ⟨x,p⟩
    simp only [comp_apply, f, Prod.map_apply, id_eq, cut, Equiv.symm_apply_apply, ↓reduceIte]
    rfl
  rw [face_eq, he]
  symm
  refine b.price.pull_eq ?_ ?_ _ hz
  · rintro _ _ _ ⟨r,t⟩
    exact ⟨fun h => congrArg (fun z => e ⟨i,z⟩) (r h), t⟩
  · exact Injective.prodMap (fun _ _ h => by simpa using e.injective h) injective_id

include tag
private lemma scene_supp (p : Plane) :
    (g.portLayout.scene p X).supp ⊆ (↑(insert p (s.image wall)) : Set Plane) := by
  push_cast
  apply (Layout.supp_prod ..).trans
  refine Set.union_subset (fun a ha => .inl (Layout.supp_atom _ _ ha)) ?_
  rw [PortLayout.bank, Layout.supp_map]
  exact fun _ ha => .inr (Set.image_mono tag.supp ha)

private lemma block (p : Plane) :
    Profile.Block (insert p (s.image wall)) (g.portLayout.scene p X) (cut g e) := by
  intro a ha i j x y r hx hy
  obtain ⟨rfl, hhx⟩ := of_cut hx
  obtain ⟨rfl, hhy⟩ := of_cut hy
  rcases Finset.mem_insert.mp ha with he | ha
  · rw [r.1 he]
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ha
  exact tag.sep z hz ((PortLayout.bank_rel_wall ..).mp r.2) hhx hhy

variable [Fintype I] [Fintype X] [∀ i, Fintype (A i)]

theorem face (b : VolumeData) (h : ℝ) :
    g.face b h ^ (b.band s h)⁻¹ =
      ∑ i, (g.slice e i).face b h ^ (b.band s h)⁻¹ := by
  rcases isEmpty_or_nonempty X with he | hn
  · have : ∀ i, IsEmpty (A i) := fun i => ⟨fun x => isEmptyElim (e ⟨i,x⟩)⟩
    simp [face_empty, Real.zero_rpow, (b.band_pos tag.nonempty h).ne']
  have he : vec g.mat = ∑ i, cut g e i := by
    ext ⟨x,p⟩
    simp [vec, cut]
  rw [face_eq, he, VolumeData.band,
    b.price.direct (block tag _) (by simp) (scene_supp tag _)]
  simp only [cut_price]

theorem total (b : VolumeData) :
    g.total b = ∑ i, (g.slice e i).total b +
      width (s.image wall) / 2 * SumAsymptotics.income (fun i => Fintype.card (A i)) := by
  apply tendsto_nhds_unique (g.tends_total b)
  apply SumAsymptotics.tends (fun i => Nat.cast_nonneg _) _
    (fun i => (g.slice e i).tends_fee b)
    (b.tends_band_gap tag.nonempty) (b.tends_band tag.nonempty)
  · refine .of_forall (fun h => ?_)
    simp only [fee_mass _ _ _ (b.band_pos tag.nonempty h)]
    exact tag.face b h
  · rw [← Fintype.card_congr e, Fintype.card_sigma, Nat.cast_sum]

end Tagged

/-- Embedding of port layouts registering the same generator. -/
structure Injection (g g' : Gen X) where
  map : g.portLayout.port → g'.portLayout.port
  loc : g.portLayout.net.Local g'.portLayout.net map
  inj : Injective map
  eq : ∀ x p, g'.mat x (map p) = g.mat x p
  zero : ∀ x, ∀ p ∉ Set.range map, g'.mat x p = 0

namespace Injection

variable [Fintype X] {g g' : Gen X} (u : Injection g g') (b : VolumeData)
include u

theorem face (h : ℝ) : g'.face b h = g.face b h := by
  rcases isEmpty_or_nonempty X with he | hn
  · rw [face_empty, face_empty]
  have e : vec g.mat = vec g'.mat ∘ Prod.map id u.map :=
    funext (fun _ => (u.eq _ _).symm)
  rw [face_eq, face_eq, e]
  symm
  refine b.price.pull_eq ?_ (injective_id.prodMap u.inj) _ ?_
  · rintro _ _ _ ⟨r,t⟩
    exact ⟨r, (PortLayout.bank_rel ..).mpr (fun y hy =>
      u.loc _ ((PortLayout.bank_rel ..).mp t y hy))⟩
  · rintro ⟨x,p⟩ hz
    exact u.zero x p (by rintro ⟨q,rfl⟩; exact hz ⟨(x,q), rfl⟩)

theorem fee (h : ℝ) : g'.fee b h = g.fee b h := by
  rw [Gen.fee, Gen.fee, u.face]

theorem vol : g'.vol b = g.vol b := by simp only [Gen.vol, u.fee]

theorem total : g'.total b = g.total b := by rw [Gen.total, Gen.total, u.vol]

end Injection

variable [Fintype I] [Nonempty I] (g : ∀ i, Gen (A i))

def injectSigma (i : I) : Injection (g i) ((sigma g).slice (Equiv.refl _) i) where
  map := PortLayout.tag (fun i => (g i).portLayout) i
  loc := by intro _ _ _ r; exact (PortLayout.tag_rel ..).mpr r
  inj := PortLayout.tag_injective ..
  eq := sigma_mat_tag g i
  zero := sigma_mat_eq_zero g i

abbrev tagSites : Finset ℝ := PortLayout.tagSites (fun i => (g i).portLayout)

theorem tagged_sigma : Tagged (sigma g) (tagSites g) Sigma.fst where
  nonempty := ⟨_, PortLayout.zero_mem_tagSites _⟩
  supp := fun _ h => PortLayout.sites_sigma_subset _
    ((PortLayout.mem_sites ..).mpr (.inr h))
  sep := by
    rintro y hy ⟨i,x⟩ ⟨j,z⟩ p q r hx hz
    obtain ⟨p,rfl⟩ := not_not.mp (fun h => hx (sigma_mat_eq_zero g i x p h))
    obtain ⟨q,rfl⟩ := not_not.mp (fun h => hz (sigma_mat_eq_zero g j z q h))
    exact PortLayout.tag_sector _ hy r

variable [∀ i, Fintype (A i)] (b : VolumeData)

theorem face_sigma (h : ℝ) :
    (sigma g).face b h ^ (b.band (tagSites g) h)⁻¹ =
      ∑ i, (g i).face b h ^ (b.band (tagSites g) h)⁻¹ := by
  rw [Tagged.face (e := Equiv.refl _) (tagged_sigma g)]
  simp only [(injectSigma g _).face]

theorem total_sigma :
    (sigma g).total b = ∑ i, (g i).total b +
      width ((tagSites g).image wall) / 2 * SumAsymptotics.income (fun i => Fintype.card (A i)) := by
  rw [Tagged.total (e := Equiv.refl _) (tagged_sigma g)]
  simp only [(injectSigma g _).total]

theorem total_sigma_ge : ∑ i, (g i).total b ≤ (sigma g).total b := by
  rw [total_sigma]
  exact le_add_of_nonneg_right (mul_nonneg
    (div_nonneg width_wall_nonneg (by norm_num))
    (SumAsymptotics.income_nonneg (fun _ => Nat.cast_nonneg _)))

theorem total_sigma_le {r : ℝ} (hr : ∀ i, (g i).portLayout.rad ≤ r) :
    (sigma g).total b ≤ ∑ i, (g i).total b +
      (∑ i, (Fintype.card (A i) : ℝ)) * r * Real.log (Fintype.card I) := by
  rw [total_sigma, mul_comm _ r, mul_assoc r]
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
