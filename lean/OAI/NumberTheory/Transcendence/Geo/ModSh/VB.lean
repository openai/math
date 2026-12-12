module

public import OAI.NumberTheory.Transcendence.Geo.QC.Finite
public import OAI.NumberTheory.Transcendence.Geo.ModSh.TopAlgebra

/-!
# Vector bundles and rank

Building on `ModSh.VB`, we introduce `VBOfRank`; also products, tensor products.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.ModSh

open Filter Topology

variable {X : Type} [TopologicalSpace X] {R : RingSh (TopSite X)}
  {M : ModSh R} {N : ModSh R} {x : X} {U : Set X}
  {ι κ : Type*} {a b : ℕ}

def VBOfRank (M : ModSh R) (n : ℕ) : Prop :=
  ∀ x : X, M.FreeAt x (Fin n)

lemma FreeAt.reindex (h : M.FreeAt x ι) (e : ι ≃ κ) : M.FreeAt x κ := by
  obtain ⟨U, hx, hU⟩ := h
  exact ⟨U, hx, hU.reindex e⟩

namespace VBOfRank

lemma vb (h : M.VBOfRank a) : M.VB :=
  fun x ↦ (h x).vbAt

lemma fp (h : M.VBOfRank a) : M.FP :=
  h.vb.fp

lemma exists_basis (h : M.VBOfRank a) (x : X) : Nonempty (Module.Basis (Fin a) (R x) (M x)) :=
  (h x).exists_basis

lemma finrank (h : M.VBOfRank a) (x : X) [Nontrivial (R x)] :
    Module.finrank (R x) (M x) = a := by
  obtain ⟨b⟩ := h.exists_basis x
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin]

lemma of_bijective (h : M.VBOfRank a) (f : M.Hom N) (hf : ∀ y, Function.Bijective (f y)) :
    N.VBOfRank a :=
  fun x ↦ (h x).of_bijective (f.homRegAt x) (.of_forall hf)

lemma of_equiv (h : M.VBOfRank a) (e : M.Equiv N) : N.VBOfRank a :=
  h.of_bijective e.toHom (fun y ↦ (e y).bijective)

end VBOfRank

lemma vbOfRank_of_freeAt [Finite ι] (h : ∀ x, M.FreeAt x ι) (e : Nat.card ι = a) :
    M.VBOfRank a :=
  fun x ↦ (h x).reindex (Finite.equivFinOfCardEq e)

lemma FreeOn.vbOfRank [Finite ι] (h : M.FreeOn Set.univ ι) (e : Nat.card ι = a) :
    M.VBOfRank a :=
  vbOfRank_of_freeAt (fun _ ↦ ⟨_, univ_mem, h⟩) e

lemma _root_.OAI.NumberTheory.Transcendence.RingSh.vbOfRank_self (R : RingSh (TopSite X)) :
    R.self.VBOfRank 1 :=
  (R.freeOn_self _).vbOfRank (by simp)

lemma _root_.OAI.NumberTheory.Transcendence.RingSh.vbOfRank_free (R : RingSh (TopSite X)) [Finite ι]
    (e : Nat.card ι = a) : (R.free ι).VBOfRank a :=
  (R.freeOn_free ι _).vbOfRank e

lemma vbOfRank_iff_fp_basis :
    M.VBOfRank a ↔ M.FP ∧ ∀ x, Nonempty (Module.Basis (Fin a) (R x) (M x)) :=
  ⟨fun h ↦ ⟨h.fp, h.exists_basis⟩,
   fun h x ↦ (h.1 x).freeAt (h.2 x).some⟩

lemma vbOfRank_iff_vb_finrank [∀ x, Nontrivial (R x)] :
    M.VBOfRank a ↔ M.VB ∧ ∀ x, Module.finrank (R x) (M x) = a := by
  refine ⟨fun h ↦ ⟨h.vb, fun x ↦ h.finrank x⟩, fun h x ↦ ?_⟩
  have := (h.1 x).free
  have := (h.1 x).finite
  exact (h.1 x).fpAt.freeAt (Module.finBasisOfFinrankEq _ _ (h.2 x))
lemma FreeOn.prod (hM : M.FreeOn U ι) (hN : N.FreeOn U κ) :
    (M.prod N).FreeOn U (ι ⊕ κ) := by
  obtain ⟨s, hs, bs⟩ := freeOn_iff_basis.mp hM
  obtain ⟨t, ht, bt⟩ := freeOn_iff_basis.mp hN
  rw [freeOn_iff_basis]
  refine ⟨Sum.elim (fun i ↦ (M.inl N).rawMap (s i)) (fun j ↦ (M.inr N).rawMap (t j)),
    fun k ↦ ?_, fun x hx ↦ ?_⟩
  · cases k with
    | inl i => exact (M.inl N).regOn (hs i)
    | inr j => exact (M.inr N).regOn (ht j)
  · obtain ⟨b, hb⟩ := bs x hx
    obtain ⟨c, hc⟩ := bt x hx
    refine ⟨b.prod c, fun k ↦ ?_⟩
    rw [Module.Basis.prod_apply]
    cases k <;> simp [hb, hc]

lemma FreeOn.tensor (hM : M.FreeOn U ι) (hN : N.FreeOn U κ) :
    (M.tensor N).FreeOn U (ι × κ) := by
  obtain ⟨s, hs, bs⟩ := freeOn_iff_basis.mp hM
  obtain ⟨t, ht, bt⟩ := freeOn_iff_basis.mp hN
  rw [freeOn_iff_basis]
  refine ⟨_, fun k ↦ regOn_tmul (hs k.1) (ht k.2), fun x hx ↦ ?_⟩
  obtain ⟨b, hb⟩ := bs x hx
  obtain ⟨c, hc⟩ := bt x hx
  exact ⟨b.tensorProduct c, fun ⟨i, j⟩ ↦ by rw [Module.Basis.tensorProduct_apply, hb, hc]⟩

lemma FreeAt.prod (hM : M.FreeAt x ι) (hN : N.FreeAt x κ) :
    (M.prod N).FreeAt x (ι ⊕ κ) := by
  obtain ⟨U, hu, h⟩ := hM
  obtain ⟨V, hv, k⟩ := hN
  exact ⟨_, inter_mem hu hv, (h.mono Set.inter_subset_left).prod (k.mono Set.inter_subset_right)⟩

lemma VBAt.prod (hM : M.VBAt x) (hN : N.VBAt x) : (M.prod N).VBAt x := by
  obtain ⟨ι, hι, h⟩ := hM
  obtain ⟨κ, hκ, k⟩ := hN
  exact (h.prod k).vbAt

lemma VB.prod (hM : M.VB) (hN : N.VB) : (M.prod N).VB :=
  fun x ↦ (hM x).prod (hN x)

lemma VBOfRank.prod (hM : M.VBOfRank a) (hN : N.VBOfRank b) :
    (M.prod N).VBOfRank (a + b) :=
  fun x ↦ ((hM x).prod (hN x)).reindex finSumFinEquiv

lemma FreeAt.tensor (hM : M.FreeAt x ι) (hN : N.FreeAt x κ) :
    (M.tensor N).FreeAt x (ι × κ) := by
  obtain ⟨U, hu, h⟩ := hM
  obtain ⟨V, hv, k⟩ := hN
  exact ⟨_, inter_mem hu hv, (h.mono Set.inter_subset_left).tensor (k.mono Set.inter_subset_right)⟩

lemma VBAt.tensor (hM : M.VBAt x) (hN : N.VBAt x) : (M.tensor N).VBAt x := by
  obtain ⟨ι, hι, h⟩ := hM
  obtain ⟨κ, hκ, k⟩ := hN
  exact (h.tensor k).vbAt

lemma VB.tensor (hM : M.VB) (hN : N.VB) : (M.tensor N).VB :=
  fun x ↦ (hM x).tensor (hN x)

lemma VBOfRank.tensor (hM : M.VBOfRank a) (hN : N.VBOfRank b) :
    (M.tensor N).VBOfRank (a * b) :=
  fun x ↦ ((hM x).tensor (hN x)).reindex finProdFinEquiv

variable {L : ι → ModSh R} {J : ι → Type*}

lemma FreeOn.pi [Finite ι] (h : ∀ i, (L i).FreeOn U (J i)) :
    (ModSh.pi L).FreeOn U (Sigma J) := by
  classical
  let := Fintype.ofFinite ι
  choose s hs bs using fun i ↦ freeOn_iff_basis.mp (h i)
  rw [freeOn_iff_basis]
  refine ⟨_, fun k ↦ (single L k.1).regOn (hs k.1 k.2), fun x hx ↦ ?_⟩
  choose b hb using fun i ↦ bs i x hx
  exact ⟨Pi.basis b, fun k ↦ by rw [Pi.basis_apply, hb]; rfl⟩

lemma FreeAt.pi [Finite ι] (h : ∀ i, (L i).FreeAt x (J i)) :
    (ModSh.pi L).FreeAt x (Sigma J) := by
  choose U hu hU using h
  exact ⟨_, iInter_mem.mpr hu, FreeOn.pi fun i ↦ (hU i).mono (Set.iInter_subset U i)⟩

lemma VBAt.pi [Finite ι] (h : ∀ i, (L i).VBAt x) : (ModSh.pi L).VBAt x := by
  choose J hJ b using h
  exact (FreeAt.pi b).vbAt

lemma VB.pi [Finite ι] (h : ∀ i, (L i).VB) : (ModSh.pi L).VB :=
  fun x ↦ VBAt.pi fun i ↦ h i x

lemma VBOfRank.pi [Fintype ι] {d : ι → ℕ} (h : ∀ i, (L i).VBOfRank (d i)) :
    (ModSh.pi L).VBOfRank (∑ i, d i) :=
  vbOfRank_of_freeAt (fun x ↦ FreeAt.pi fun i ↦ h i x) (by simp)

end OAI.NumberTheory.Transcendence.ModSh
