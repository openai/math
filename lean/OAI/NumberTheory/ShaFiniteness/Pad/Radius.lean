module

public import OAI.NumberTheory.ShaFiniteness.Pad.Orbit
import OAI.NumberTheory.RankCircuits.Place.Uniformizer

/-!
# Uniformizers and inertia

We have a uniformizer candidate from XL with norm p^{-1/r},
where r is at least the size of the residue class. Taking a product
over absolute inertia conjugates gives the opposite inequality.
It also shows that absolute inertia indeed realizes all the
embeddings in a single residue class.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Ram
open OAI.NumberTheory.RankCircuits NumberField IntermediateField

variable {p : Nat.Primes} {K : Amb} [NumberField K] {e : Pad p}

open Real

def rad (K : Amb) (e : Pad p) : ℝ := exp (-log p.val / idx K e)

lemma invp_pos (p : Nat.Primes) : 0 < (p.val : ℝ)⁻¹ :=
  inv_pos_of_pos (by exact_mod_cast p.property.pos)

omit [NumberField K] in
lemma rad_pos : 0 < rad K e := exp_pos _

lemma rad_lt : rad K e < 1 :=
  exp_lt_one_iff.mpr (div_neg_of_neg_of_pos
    (neg_neg_of_pos (log_pos (by exact_mod_cast p.property.one_lt)))
    (Nat.cast_pos.mpr idx_pos))

lemma rad_pow : rad K e ^ idx K e = (p.val : ℝ)⁻¹ := by
  rw [rad, ← exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_pos.mpr idx_pos).ne', exp_neg,
    exp_log (by exact_mod_cast p.property.pos)]

open scoped Classical

private def images (K : Amb) [NumberField K] (e : Pad p) (x : ℂ) :=
  Finset.univ.image (fun a : Orbit K e => rep a x)


private lemma image_pow {x : ℂ} (hx : x ∈ loc K e) (lt : ‖e x‖ < 1) :
    ‖e x‖ ^ (images K e x).card ≤ (p.val : ℝ)⁻¹ := by
  let s := images K e x
  have perm {g : AutC} (hg : g ∈ inertia e) {y} (hy : y ∈ s) : g y ∈ s := by
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rep_smul ⟨g,hg⟩ a hx⟩
  have hm : (∏ y ∈ s, y) ∈ ur e := by
    refine mem_iff_fixed.mpr fun g hg => ?_
    rw [map_prod]
    refine Finset.prod_bijective g g.bijective
      (fun y => ⟨perm hg, fun hy => ?_⟩) (fun _ _ => rfl)
    exact g.symm_apply_apply y ▸ perm ((inertia e).inv_mem hg) hy
  have he : ‖e (∏ y ∈ s, y)‖ = ‖e x‖ ^ s.card := by
    rw [map_prod, norm_prod, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun y hy => ?_
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hy
    exact rep_norm a hx
  have hs : 0 < s.card := by simp [s, images]
  exact he ▸ ur_bound hm (he.trans_lt (pow_lt_one₀ (norm_nonneg _) lt hs.ne'))


lemma le_rad {x : ℂ} (hx : x ∈ loc K e) (lt : ‖e x‖ < 1) : ‖e x‖ ≤ rad K e := by
  apply le_of_pow_le_pow_left₀ (idx_pos (K := K) (e := e)).ne' rad_pos.le
  rw [rad_pow]
  refine le_trans (pow_le_pow_of_le_one (norm_nonneg _) lt.le ?_) (image_pow hx lt)
  rw [← card_orbit, ← Finset.card_univ]
  exact Finset.card_image_le

structure Uniform (K : Amb) (e : Pad p) (x : ℂ) : Prop where
  mem : x ∈ loc K e
  norm : ‖e x‖ = rad K e

lemma Uniform.inj {x} (hx : Uniform K e x) :
    Function.Injective (fun a : Orbit K e => rep a x) := by
  have h := image_pow hx.mem (hx.norm.trans_lt rad_lt)
  rw [hx.norm, ← rad_pow (K := K) (e := e)] at h
  have hi := (pow_right_strictAnti₀ rad_pos rad_lt).le_iff_ge.mp h
  rw [← card_orbit, ← Finset.card_univ] at hi
  simpa using Finset.card_image_iff.mp (hi.antisymm' Finset.card_image_le)

private lemma orbit_result (K : Amb) [NumberField K] (e : Pad p) :
    cluster (padRes K e) = Finset.univ.image (emb (K := K) (e := e)) ∧
      ∃ x : K, Uniform K e x := by
  obtain ⟨x,n,hn,hx⟩ := exists_uniform_aux (padRes K e)
  change ‖e x‖ ^ n = _ at hx
  let S := Finset.univ.image (emb (K := K) (e := e))
  have hc : S.card = idx K e := (Finset.card_image_of_injective _ emb_injective).trans
    (Finset.card_univ.trans card_orbit)
  have hs : S ⊆ cluster (padRes K e) := Finset.image_subset_iff.mpr fun a _ => emb_mem a
  have hm := le_loc (e := e) x.property
  have hl : ‖e x‖ < 1 := by
    by_contra! h
    exact (inv_lt_one_of_one_lt₀ (by exact_mod_cast p.property.one_lt)).not_ge
      ((one_le_pow₀ h).trans_eq hx)
  have hu := le_rad hm hl
  have hn' : n ≤ idx K e := (pow_right_strictAnti₀ rad_pos rad_lt).le_iff_ge.mp
    ((rad_pow (K := K) (e := e)).trans_le
      (hx.symm.trans_le (pow_le_pow_left₀ (norm_nonneg _) hu _)))
  refine ⟨(Finset.eq_of_subset_of_card_le hs (by rw [hc]; exact hn.trans hn')).symm,
    x, hm, hu.antisymm (le_of_pow_le_pow_left₀
      (idx_pos (K := K) (e := e)).ne' (norm_nonneg _) ?_)⟩
  rw [rad_pow, ← hx, hn'.antisymm (by rw [← hc]; exact (Finset.card_le_card hs).trans hn)]


lemma exists_uniform (K : Amb) [NumberField K] (e : Pad p) : ∃ x : 𝓞 K, Uniform K e x := by
  obtain ⟨y,hy⟩ := (orbit_result K e).2
  let v := padRes K e
  obtain ⟨x,hx,_⟩ := weak_single v y (hy.norm.trans_le rad_lt.le)
    (fun _ => rad K e) (fun _ => rad_pos)
  exact ⟨x, le_loc (x : K).property, (cp_norm_eq_of_sub_lt
    ((hx v rfl).trans_eq hy.norm.symm)).trans hy.norm⟩

lemma cluster_iff {w : FinEmb K p} :
    w ∈ cluster (padRes K e) ↔ ∃ a : Orbit K e, emb a = w := by
  simp [(orbit_result K e).1]

end OAI.NumberTheory.ShaFiniteness.Ram
