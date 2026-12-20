module

public import OAI.NumberTheory.ShaFiniteness.Seed.Often
public import OAI.NumberTheory.ShaFiniteness.Spec.Table
public import OAI.NumberTheory.ShaFiniteness.Switches

/-!
# Event probabilities
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Spec


open OAI.NumberTheory.RankCircuits EC Seed Module
variable {K : Amb} [NumberField K] {p : Nat.Primes}

lemma both {f g : Pad p → Prop} {a b}
    (hf : Often K (1-a) f) (hg : Often K b g) :
    Often K (b-a) (fun e => f e ∧ g e) := by
  classical
  obtain ⟨s,hs,hf⟩ := hf
  obtain ⟨t,ht,hg⟩ := hg
  refine ⟨s ∩ t, ?_, fun e he => ⟨hf _ (Finset.mem_inter.mp he).1,
    hg _ (Finset.mem_inter.mp he).2⟩⟩
  have h := Finset.card_le_univ (s ∪ t)
  rw [NumberField.Embeddings.card] at h
  have eq := Finset.card_union_add_card_inter s t
  rify at h eq
  linarith!

lemma every {ι : Type} [Fintype ι] {f : ι → Pad p → Prop} {a}
    (h : ∀ i, Often K (1-a) (f i)) :
    Often K (1-Fintype.card ι * a) (fun e => ∀ i, f i e) := by
  classical
  suffices ∀ s : Finset ι, Often K (1-s.card * a) (fun e => ∀ i ∈ s, f i e) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨Finset.univ, by simp [NumberField.Embeddings.card], by simp⟩
  | @insert i s hi ih =>
    simpa only [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul,
      one_mul, ← sub_sub, Finset.forall_mem_insert] using both (h i) ih

variable [IsGalois ℚ K]

lemma branches {f : Pad p → Prop} {r} (h : Often K r f) (e : Pad p) :
    ∃ s : Finset Gal(K/ℚ), r * Nat.card Gal(K/ℚ) ≤ s.card ∧
      ∀ σ ∈ s, f ((above σ).trans e) := by
  let w := padRes K e
  let E : Gal(K/ℚ) ≃ FinEmb K p :=
    Equiv.ofBijective (fun σ => w.comp σ) (by
      rw [Nat.bijective_iff_injective_and_card, IsGalois.card_aut_eq_finrank,
        Nat.card_eq_fintype_card, NumberField.Embeddings.card]
      exact ⟨fun _ _ h => AlgEquiv.ext fun x => w.injective (RingHom.congr_fun h x), rfl⟩)
  obtain ⟨s,hs,h⟩ := h
  refine ⟨s.map E.symm.toEmbedding, ?_, fun σ hσ => h _ ?_⟩
  · rwa [Finset.card_map, IsGalois.card_aut_eq_finrank]
  · obtain ⟨_,hw,rfl⟩ := Finset.mem_map.mp hσ
    rw [vertical_res]
    change E (E.symm _) ∈ _
    rwa [E.apply_symm_apply]

variable {E : Geo} {u : Param} {B : Arena E u K} {M : Type}

lemma event (S : Switch B M)
    (sh : FinEmb K B.p → M → u.Γ) (tag : VPlace K B.p → M → u.Γ)
    {f g : Pad B.p → Prop}
    (hf : Often K (1 - (u.P ^ 100)⁻¹) f)
    (hg : Often K (u.X ^ 40)⁻¹ g)
    (h : ∀ (e : Pad B.p) (σ : Gal(K/ℚ)), f e → g e → f ((above σ).trans e) →
      S.CanShift (padRes K e) σ (tag (VPlace.mk (padRes K ((above σ).trans e))))
        (sh (padRes K e))) :
    ∃ ev, S.Realizes ev sh tag := by
  have ev : Often K (2 * u.X ^ 40)⁻¹ (fun e => f e ∧ g e) :=
    (both hf hg).imp (by rw [le_sub_iff_add_le]; money only) (fun _ => id)
  have ok : Often K (1 - 1/u.X) f :=
    hf.imp (sub_le_sub le_rfl (by money only)) (fun _ => id)
  obtain ⟨s,hs,hs'⟩ := ev
  refine ⟨s,?_,?_⟩
  · rw [Nat.card_eq_fintype_card, NumberField.Embeddings.card, mul_comm]
    exact (inv_mul_le_iff₀ (by money only)).mp hs
  · intro w hw
    obtain ⟨e,rfl⟩ := padRes_surjective _ _ w
    obtain ⟨s',hs,hh⟩ := branches ok e
    exact ⟨s',hs, fun σ hσ => vertical_res e σ ▸
      h e σ (hs' e hw).1 (hs' e hw).2 (hh _ hσ)⟩

end OAI.NumberTheory.ShaFiniteness.Spec
