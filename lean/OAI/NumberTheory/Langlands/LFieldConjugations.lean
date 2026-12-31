module

public import OAI.NumberTheory.Langlands.GaloisConjugations
public import OAI.NumberTheory.Langlands.GField.Qi
public import OAI.NumberTheory.Langlands.GField.Restrict

/-!
# Complex conjugations, including restriction and the Gaussian field
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

open NumberField

variable {K : Type} [Field K] [NumberField K]

theorem inv_of_mem_conjugations {c} : c ∈ conjugations K → c⁻¹ = c :=
  fun ⟨_,h⟩ => h.symm.ext h

theorem conjugations_conj {c} (h : c ∈ conjugations K) (g) :
    g * c * g⁻¹ ∈ conjugations K := by
  obtain ⟨φ,h⟩ := h
  have t := h.comp g⁻¹
  rw [inv_inv] at t
  exact ⟨_,t⟩

variable [IsGalois ℚ K]

theorem embedding_has_conjugation (φ : K →+* ℂ) :
    ∃ c : Gal(K/ℚ), ComplexEmbedding.IsConj φ c := by
  obtain ⟨g,hg⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ)
    φ (ComplexEmbedding.conjugate φ) (Subsingleton.elim ..)
  exact ⟨g.symm, hg.symm⟩

instance : Nonempty (conjugations K) := by
  obtain ⟨c,hc⟩ := embedding_has_conjugation (Classical.arbitrary (K →+* ℂ))
  exact ⟨c, _, hc⟩

theorem conjugations_nonempty (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    (conjugations K).Nonempty := Set.nonempty_coe_sort.mp inferInstance

theorem conjugations_isConj {c d} (h : c ∈ conjugations K) (k : d ∈ conjugations K) :
    ∃ g, g * c * g⁻¹ = d := by
  obtain ⟨φ,h⟩ := h
  obtain ⟨ψ,k⟩ := k
  obtain ⟨g,rfl⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ)
    φ ψ (Subsingleton.elim ..)
  have t := (h.comp g⁻¹).ext k
  rw [inv_inv] at t
  exact ⟨g,t⟩

theorem conjugations_one (h : 1 ∈ conjugations K) :
    conjugations K = {1} :=
  Set.Subset.antisymm (by
    intro c hc
    obtain ⟨g,rfl⟩ := conjugations_isConj h hc
    rw [mul_one, mul_inv_cancel]
    exact rfl) (Set.singleton_subset_iff.mpr h)

namespace GField

variable {F E : GField}

theorem res_mem_conjugations (h : F ≤ E) {c} (hc : c ∈ conjugations E) :
    res h c ∈ conjugations F := by
  obtain ⟨φ,hc⟩ := hc
  refine ⟨φ.comp (incl h), RingHom.ext (fun x => ?_)⟩
  change star (φ ((incl h) x)) = φ ((incl h) ((res h c) x))
  rw [incl_res, hc.eq]

theorem res_conjugations (h : F ≤ E) :
    res h '' conjugations E = conjugations F := by
  refine Set.Subset.antisymm (Set.image_subset_iff.mpr (fun _ => res_mem_conjugations h)) ?_
  intro c hc
  obtain ⟨d,hd⟩ := conjugations_nonempty E
  obtain ⟨g,rfl⟩ := conjugations_isConj (res_mem_conjugations h hd) hc
  obtain ⟨a,rfl⟩ := surjective_res h g
  exact ⟨_, conjugations_conj hd a, by rw [map_mul, map_mul, map_inv]⟩

theorem one_notMem_conjugations (h : qi ≤ F) : 1 ∉ conjugations F := by
  rintro ⟨φ,hφ⟩
  obtain ⟨i,hi⟩ := (qi_le_iff F).mp h
  let f := (ComplexEmbedding.isConj_one_iff.mp hφ).embedding
  have he : f i ^ 2 = -1 := by rw [← map_pow, hi, map_neg, map_one]
  linarith [sq_nonneg (f i)]

/-- Complex conjugation on ℚ(i). -/
def qiConj : qi.G := (conjugations_nonempty qi).choose

theorem qiConj_mem : qiConj ∈ conjugations qi :=
  (conjugations_nonempty qi).choose_spec

theorem qiConj_ne_one : qiConj ≠ 1 :=
  fun h => one_notMem_conjugations le_rfl (h ▸ qiConj_mem)

theorem qi_cases (g : qi.G) : g = 1 ∨ g = qiConj := by
  change g ∈ ({1, qiConj} : Set qi.G)
  have : ({1, qiConj} : Set qi.G) = Set.univ :=
    Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by
      rw [Set.ncard_pair qiConj_ne_one.symm, Set.ncard_univ, card_G, d_qi])
  exact this ▸ Set.mem_univ _

theorem conjugations_qi : conjugations qi = {qiConj} := by
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr qiConj_mem)
  intro c hc
  exact (qi_cases c).resolve_left (fun h => one_notMem_conjugations le_rfl (h ▸ hc))

theorem res_qi (h : qi ≤ F) {c} (hc : c ∈ conjugations F) :
    res h c = qiConj :=
  Set.mem_singleton_iff.mp (conjugations_qi ▸ res_mem_conjugations h hc)

/-- Two distinct conjugations at a level containing i give a nonidentity
color not among the conjugations. -/
theorem mul_conjugations (h : qi ≤ F) {c d} (hc : c ∈ conjugations F)
    (hd : d ∈ conjugations F) (hne : c ≠ d) :
    c * d ≠ 1 ∧ c * d ∉ conjugations F := by
  constructor
  · rwa [Ne, mul_eq_one_iff_eq_inv, inv_of_mem_conjugations hd]
  · intro hj
    have t := res_qi h hj
    rw [map_mul, res_qi h hc, res_qi h hd] at t
    exact qiConj_ne_one (mul_left_cancel (t.trans (mul_one _).symm))

end GField
end OAI.NumberTheory.Langlands
