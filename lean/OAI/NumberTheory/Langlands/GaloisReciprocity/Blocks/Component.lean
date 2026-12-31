module

public import OAI.NumberTheory.Langlands.LAG.Topology
public import OAI.NumberTheory.Langlands.GM.Component
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Algebraic component utilities. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Blocks

open Filter Topology

open LAG

variable {G : Type} [Group G] [Coord ℂ G] [RegularGroup ℂ G]

variable (G) in
def coreGroup := GM.idComp ℂ (⊤ : Subgroup G)

instance : (coreGroup G).Normal :=
  Subgroup.normalizer_eq_top_iff.mp (top_le_iff.mp GM.le_normalizer_idComp)

variable (G) in
abbrev Pieces := G ⧸ coreGroup G

def piece : G →* Pieces G := QuotientGroup.mk' _

lemma piece_id {g : G} : piece g = 1 ↔ g ∈ coreGroup G := QuotientGroup.eq_one_iff g

variable [Affine ℂ G]

instance : (coreGroup G).FiniteIndex := by
  rw [← Subgroup.isFiniteRelIndex_top_iff]
  exact GM.idComp_finiteIndex

lemma piece_closed (s : Set (Pieces G)) : ZClosed ℂ (piece ⁻¹' s) := by
  refine GM.zClosed_of_sat (G := ⊤) zClosed_univ (Set.subset_univ _) (fun x hx y hy => ?_)
  change piece (x*y) ∈ s
  rwa [map_mul, piece_id.mpr hy, mul_one]

lemma piece_surj {X : Type} {f : X → G}
    (hf : ZDense ℂ (Set.range f)) : Function.Surjective (piece ∘ f) := by
  intro a
  obtain ⟨g, rfl⟩ := (QuotientGroup.mk'_surjective (coreGroup G)) a
  exact zClosure_minimal (by rintro _ ⟨x, rfl⟩; exact ⟨x, rfl⟩)
    (piece_closed (Set.range (piece ∘ f))) (hf.mem_zClosure g)

lemma range_zone {X : Type} {f : X → G} (hf : ZDense ℂ (Set.range f))
    (R : Subgroup (Pieces G))
    {t : Set (R.comap piece)}
    (h : ∀ x (hx : piece (f x) ∈ R), ⟨f x, hx⟩ ∈ t) :
    ZDense ℂ t := by
  have hl : coreGroup G ≤ R.comap piece := by
    intro g hg; change piece g ∈ R
    rw [piece_id.mpr hg]; exact R.one_mem
  refine zDense_subtype_iff.mpr (Set.Subset.trans
    (GM.dense_between (G := ⊤) zClosed_univ le_top hl (Set.subset_univ (Set.range f))
      (fun g _ => hf.mem_zClosure g)) (zClosure_mono ?_))
  rintro _ ⟨hx, x, rfl⟩
  exact ⟨_, h x hx, rfl⟩

lemma piece_w (w : ℂˣ →* G) (z : ℂˣ) : piece (w z) = 1 := by
  have h0 : Nat.card (Pieces G) ≠ 0 := Nat.card_pos.ne'
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq z.val (Nat.pos_of_ne_zero h0)
  have h : a ≠ 0 := by rintro rfl; exact z.ne_zero (ha.symm.trans (zero_pow h0))
  rw [← show (Units.mk0 a h) ^ _ = z from Units.ext ha, map_pow, map_pow, pow_card_eq_one']

omit [Affine ℂ G] in
lemma core_clopen {s : Set G} (h : ZClosed ℂ s) (h' : ZClosed ℂ sᶜ) (h1 : 1 ∈ s) :
    (coreGroup G : Set G) ⊆ s := by
  refine (GM.zIrred_idComp.subset_or h h' (by simp)).resolve_right (fun hx => ?_)
  exact hx (coreGroup G).one_mem h1

omit [Affine ℂ G] in
lemma core_finite {X : Type} [Coord ℂ X] {f : G → X}
    (hf : Regular ℂ f) (fin : (Set.range f).Finite)
    {g : G} (hg : piece g = 1) : f g = f 1 := by
  refine core_clopen (s := f ⁻¹' {f 1}) (zClosed_singleton.preimage hf) ?_ rfl (piece_id.mp hg)
  convert (zClosed_finite (fin.sdiff (t := {f 1}))).preimage hf using 1
  ext; simp

section

variable [TopologicalSpace G] [CompatibleTopology ℂ G]

lemma piece_clopen (s : Set (Pieces G)) : IsClopen (piece ⁻¹' s) :=
  ⟨(piece_closed s).isClosed, isClosed_compl_iff.mp (piece_closed sᶜ).isClosed⟩

variable {K : Type} [Group K] [TopologicalSpace K]

lemma piece_ct {i : K →* G} (hi : Continuous i)
    {x} (hx : x ∈ connectedComponent (1 : K)) :
    piece (i x) = 1 :=
  ((piece_clopen {1}).preimage hi).connectedComponent_subset (by simp) hx

end

variable {H : Type} [Group H] [Coord ℂ H] [RegularGroup ℂ H]

lemma piece_map (φ : H →* G) (hf : Regular ℂ φ)
    {x} (hx : piece x = 1) : piece (φ x) = 1 :=
  core_clopen (s := φ ⁻¹' (piece ⁻¹' {1})) ((piece_closed _).preimage hf)
    ((piece_closed {1}ᶜ).preimage hf) (by simp) (piece_id.mp hx)

variable [Affine ℂ H] [TopologicalSpace H] [CompatibleTopology ℂ H]
variable {K : Type} [Group K] [TopologicalSpace K]

lemma piece_iff (φ : H →* G) (hf : Regular ℂ φ)
    (i : K →* H) (hi : Continuous i) (dense : ZDense ℂ (Set.range i))
    (con : ∀ k, piece (φ (i k)) = 1 → k ∈ connectedComponent (1 : K))
    (x : H) : piece x = 1 ↔ piece (φ x) = 1 := by
  refine ⟨piece_map φ hf, fun h => ?_⟩
  obtain ⟨k, (hk : piece (i k) = piece x)⟩ := piece_surj dense (piece x)
  have e := piece_map φ hf (x := i k * x⁻¹) (by simp [hk])
  rw [map_mul, map_inv, map_mul, map_inv, h, inv_one, mul_one] at e
  exact hk ▸ piece_ct hi (con k e)
