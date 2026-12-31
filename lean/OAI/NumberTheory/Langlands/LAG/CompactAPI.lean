module

public import OAI.NumberTheory.Langlands.LAG.Embedding
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle

/-!
# Compact form theorem: interface for P7 Joint

This gives the conclusions of Z:compact used in Z:joint (not the
additional conclusion about conjugacy in the identity component). Rather than
a reductivity hypothesis, we directly assume a semisimple coordinate embedding.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LAG

open Set

section Basic

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Maximal compact subgroup. -/
def MaximalCompact (K : Subgroup G) : Prop :=
  Maximal (fun L : Subgroup G => IsCompact (L : Set G)) K

lemma MaximalCompact.isCompact {K : Subgroup G} (h : MaximalCompact K) :
    IsCompact (K : Set G) := h.1

variable [Coord ℂ G]

/-- Properties of a good compact subgroup for Z:compact. -/
structure CompactForm (K : Subgroup G) : Prop where
  isCompact : IsCompact (K : Set G)
  zDense : ZDense ℂ (K : Set G)
  conjugates {L : Subgroup G} : IsCompact (L : Set G) →
    ∃ g : G, ∀ x ∈ L, g * x * g⁻¹ ∈ K
  controls (g : G) : ∃ u ∈ K, ∀ x ∈ K, g * x * g⁻¹ ∈ K → u * x * u⁻¹ = g * x * g⁻¹

variable {K : Subgroup G}

lemma CompactForm.isConj (h : CompactForm K) {x y : K} (he : IsConj (x : G) y) : IsConj x y := by
  obtain ⟨g, hg⟩ := isConj_iff.mp he
  obtain ⟨u, hu, hgu⟩ := h.controls g
  exact isConj_iff.mpr ⟨⟨u, hu⟩, Subtype.ext
    ((hgu x x.property (hg.symm ▸ y.property)).trans hg)⟩

lemma CompactForm.maximal (h : CompactForm K) : MaximalCompact K := by
  refine ⟨h.isCompact, fun L hL hle x hx => ?_⟩
  obtain ⟨g, hg⟩ := h.conjugates hL
  obtain ⟨u, hu, he⟩ := h.controls g
  let y := u⁻¹ * (g * x * g⁻¹) * u
  have hy : y ∈ K := K.mul_mem (K.mul_mem (K.inv_mem hu) (hg _ hx)) hu
  have heq : y = x := by
    apply mul_left_cancel (a := g)
    apply mul_right_cancel (b := g⁻¹)
    rw [← he y hy (hg y (hle hy))]
    dsimp [y]
    rw [mul_assoc, mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left]
  exact heq ▸ hy

end Basic

section Transfer

variable {G H : Type*} [Group G] [Group H] [Coord ℂ G] [Coord ℂ H]
  [TopologicalSpace G] [TopologicalSpace H]
  [CompatibleTopology ℂ G] [CompatibleTopology ℂ H]

lemma CompactForm.map {K : Subgroup G} (h : CompactForm K) (e : G ≃* H)
    (he : Regular ℂ e) (he' : Regular ℂ e.symm) :
    CompactForm (K.map e.toMonoidHom) where
  isCompact := h.isCompact.image he.continuous
  zDense := h.zDense.image he (zDense_range_of_surjective e.surjective)
  conjugates {L} hL := by
    obtain ⟨g, hg⟩ := h.conjugates (L := L.map e.symm.toMonoidHom) (hL.image he'.continuous)
    refine ⟨e g, fun x hx => ⟨_, hg (e.symm x) ⟨x, hx, rfl⟩, ?_⟩⟩
    change e _ = _
    simp only [map_mul, map_inv, e.apply_symm_apply]
  controls g := by
    obtain ⟨a, rfl⟩ := e.surjective g
    obtain ⟨u, hu, heq⟩ := h.controls a
    refine ⟨e u, ⟨u, hu, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    change e y = e a * e x * (e a)⁻¹ at hxy
    change e u * e x * (e u)⁻¹ = e a * e x * (e a)⁻¹
    simp only [← map_inv, ← map_mul] at hxy
    obtain rfl := e.injective hxy
    simpa only [map_mul, map_inv] using congrArg e (heq x hx hy)

variable [RegularGroup ℂ G]

lemma CompactForm.of_maximal {K L : Subgroup G} (h : CompactForm K) (hL : MaximalCompact L) :
    CompactForm L := by
  obtain ⟨g, hg⟩ := h.conjugates hL.isCompact
  let e := MulAut.conj g
  have hc := h.map e.symm
    ((regular_const.mul regular_id).mul regular_const)
    ((regular_const.mul regular_id).mul regular_const)
  have hl : L ≤ K.map e.symm.toMonoidHom :=
    fun x hx => ⟨e x, hg x hx, e.symm_apply_apply _⟩
  exact hl.antisymm (hL.2 hc.isCompact hl) ▸ hc

end Transfer
end OAI.NumberTheory.Langlands.LAG

/-! ## Theorem interface -/

namespace OAI.NumberTheory.Langlands.LAG

/-- Existence of a compact form under the semisimple embedding hypothesis. -/
class CompactAPI : Prop where
  exists_form {G : Type} [Group G] [Coord ℂ G] [RegularGroup ℂ G] [Affine ℂ G]
    [TopologicalSpace G] [CompatibleTopology ℂ G] :
    HasSemisimpleEmbedding ℂ G → ∃ K : Subgroup G, CompactForm K

section

variable [CompactAPI] {G : Type} [Group G] [Coord ℂ G] [RegularGroup ℂ G] [Affine ℂ G]
  [TopologicalSpace G] [CompatibleTopology ℂ G]

lemma HasSemisimpleEmbedding.exists_maximal (h : HasSemisimpleEmbedding ℂ G) :
    ∃ K : Subgroup G, MaximalCompact K :=
  (CompactAPI.exists_form h).imp fun _ => CompactForm.maximal

lemma MaximalCompact.form {K : Subgroup G} (h : MaximalCompact K)
    (he : HasSemisimpleEmbedding ℂ G) : CompactForm K := by
  obtain ⟨L, hL⟩ := CompactAPI.exists_form he
  exact hL.of_maximal h

end

/-! ## Conjugating into a maximal compact -/

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]

/-- Element of some compact subgroup. -/
def CompactElement (g : G) : Prop :=
  ∃ L : Subgroup G, IsCompact (L : Set G) ∧ g ∈ L

variable {g : G}

lemma CompactForm.exists_isConj [Coord ℂ G] {K : Subgroup G} (h : CompactForm K)
    (hg : CompactElement g) : ∃ x : K, IsConj g x := by
  obtain ⟨L, hL, hgL⟩ := hg
  obtain ⟨a, ha⟩ := h.conjugates hL
  exact ⟨⟨_, ha g hgL⟩, isConj_iff.mpr ⟨a, rfl⟩⟩

namespace CompactElement

lemma map (f : G →* H) (hf : Continuous f) (hg : CompactElement g) :
    CompactElement (f g) := by
  obtain ⟨L, hL, hgL⟩ := hg
  exact ⟨L.map f, hL.image hf, g, hgL, rfl⟩

lemma of_map (f : G →* H) (hf : Topology.IsClosedEmbedding f) (hg : CompactElement (f g)) :
    CompactElement g := by
  obtain ⟨L, hL, hgL⟩ := hg
  exact ⟨L.comap f, hf.isCompact_preimage hL, hgL⟩

lemma pi {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
    {g : ∀ i, G i} (h : ∀ i, CompactElement (g i)) : CompactElement g := by
  choose L hL hg using h
  exact ⟨Subgroup.pi Set.univ L, isCompact_univ_pi hL, fun i _ => hg i⟩

lemma unit {u : ℂˣ} (hu : ‖(u : ℂ)‖ = 1) : CompactElement u := by
  have hc := continuous_subtype_val (p := (· ∈ Metric.sphere (0 : ℂ) 1))
  have ht : Continuous Circle.toUnits := by
    change Continuous (fun z : Circle => (z : ℂ)) at hc
    refine Units.continuous_iff.mpr ⟨hc, (hc.comp continuous_inv).congr fun z => ?_⟩
    rw [← map_inv]
    rfl
  exact ⟨Circle.toUnits.range, isCompact_range ht,
    ⟨u.val, mem_sphere_zero_iff_norm.mpr hu⟩, Units.ext rfl⟩

lemma diag {V ι : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace (Module.End ℂ V)ˣ] [CompatibleTopology ℂ (Module.End ℂ V)ˣ]
    [Fintype ι] (b : Module.Basis ι ℂ V) {a : ι → ℂˣ} (h : ∀ i, ‖(a i : ℂ)‖ = 1) :
    CompactElement (diagonal b a) :=
  map _ (regular_diagonal b).continuous (pi fun i => unit (h i))

end CompactElement
end OAI.NumberTheory.Langlands.LAG
