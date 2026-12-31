module

public import OAI.NumberTheory.Langlands.SmRep.Contraction
public import OAI.NumberTheory.Langlands.SmRep.Density
import OAI.NumberTheory.Langlands.SmRep.ExactOp.ExactOpLength

/-!
# Irreducibility of external tensor products
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.SmRep

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

open scoped TensorProduct
open TopologicalSpace

variable {π : SmRep G} {σ : SmRep H}

namespace Sub

variable (S : (π.outer σ).Sub)

/-- The right-hand vectors giving columns of elementary tensors in `S`. -/
def columns : σ.Sub where
  toSubmodule := {
    carrier := {y | ∀ x : π, x ⊗ₜ[ℂ] y ∈ S}
    zero_mem' := by intro; rw [TensorProduct.tmul_zero]; exact S.zero_mem
    add_mem' := by intro _ _ ha hb x; rw [TensorProduct.tmul_add]; exact S.add_mem (ha x) (hb x)
    smul_mem' := by intro z _ ha x; rw [TensorProduct.tmul_smul]; exact S.smul_mem z (ha x)
  }
  stable := by
    intro h y hy x
    have e := S.stable (1,h) (hy x)
    rw [outer_ρ_tmul, ρ_one] at e; exact e

lemma mem_columns (y : σ) : y ∈ S.columns ↔ ∀ x : π, x ⊗ₜ[ℂ] y ∈ S :=
  Iff.rfl

lemma top_of_columns (h : S.columns = ⊤) : S = ⊤ := by
  apply S.eq_top_iff.mpr
  intro t
  induction t using TensorProduct.inductionOn with
  | add _ _ ha hb => exact S.add_mem ha hb
  | tmul x y => exact (S.mem_columns y).mp (by rw [h]; trivial) x

lemma contractLeft_mem (hp : π.Irred) (he : π.ScalarEnd)
    {t : π.outer σ} (ht : t ∈ S) (l : π →ₗ[ℂ] ℂ) :
    contractLeft σ l t ∈ S.columns := by
  intro x
  obtain ⟨s,hs,h⟩ := tensor_depends_finite (V := π) (W := σ) (D := π.V ⊗[ℂ] σ.V) t
  obtain ⟨_,_,c,g,hg⟩ := hp.density he (l.smulRight x) (hs.image Prod.fst)
  let f := (TensorProduct.mk ℂ π σ x).comp (contractLeft σ l)
  let f' := ∑ i, c i • (π.outer σ).ρ (g i,1)
  have heq : f t = f' t := by
    apply h
    rintro ⟨a,b⟩ hab
    dsimp only [f, f', LinearMap.comp_apply]
    calc
      _ = x ⊗ₜ[ℂ] (l a • b) := by rw [contractLeft_tmul]; rfl
      _ = (l.smulRight x a) ⊗ₜ[ℂ] b := by simp [TensorProduct.smul_tmul']
      _ = _ := by
        rw [← hg a ⟨(a,b),hab,rfl⟩, TensorProduct.sum_tmul, LinearMap.sum_apply]
        apply Finset.sum_congr rfl
        intro i _
        rw [LinearMap.smul_apply, outer_ρ_tmul, ρ_one, TensorProduct.smul_tmul']
  change f t ∈ S
  rw [heq]
  dsimp only [f']
  rw [LinearMap.sum_apply]
  exact S.sum_mem (fun _ _ => S.smul_mem _ (S.stable _ ht))

lemma bot_of_columns (hp : π.Irred) (he : π.ScalarEnd) (h : S.columns = ⊥) : S = ⊥ := by
  rw [← le_bot_iff]
  intro t ht
  apply contractLeft_ext
  intro l
  rw [map_zero]
  have hm := S.contractLeft_mem hp he ht l
  rw [h] at hm
  exact hm

end Sub

lemma Irred.outer_of_scalarEnd (hp : π.Irred) (hs : σ.Irred) (he : π.ScalarEnd) :
    (π.outer σ).Irred := by
  refine (irred_iff _).mpr ⟨(nontrivial_outer ..).mpr ⟨hp.nontrivial,hs.nontrivial⟩,fun S => ?_⟩
  rcases hs.eq_bot_or_eq_top S.columns with h | h
  · exact .inl (S.bot_of_columns hp he h)
  · exact .inr (S.top_of_columns h)

lemma Irred.outer [IsTopologicalGroup G] [SeparableSpace G]
    (hp : π.Irred) (hs : σ.Irred) : (π.outer σ).Irred :=
  hp.outer_of_scalarEnd hs hp.scalarEnd

lemma Irred.of_outer_left (h : (π.outer σ).Irred) : π.Irred :=
  (exactOp_outer_right G σ).irred_of_pos h fun _ _ hn =>
    (nontrivial_outer ..).mpr ⟨hn,((nontrivial_outer ..).mp h.nontrivial).2⟩

lemma Irred.of_outer_right (h : (π.outer σ).Irred) : σ.Irred :=
  (exactOp_outer_left H π).irred_of_pos h fun _ _ hn =>
    (nontrivial_outer ..).mpr ⟨((nontrivial_outer ..).mp h.nontrivial).1,hn⟩

lemma irred_outer_iff [IsTopologicalGroup G] [SeparableSpace G] :
    (π.outer σ).Irred ↔ π.Irred ∧ σ.Irred :=
  ⟨fun h => ⟨h.of_outer_left,h.of_outer_right⟩, fun h => h.1.outer h.2⟩

def outerContractRight (π : SmRep G) (σ : SmRep H) (m : σ →ₗ[ℂ] ℂ) :
    ((π.outer σ).pull (.inl G H)).Hom π :=
  ⟨contractRight π m, by
    intro g t
    change contractRight π m ((π.outer σ).ρ (g,1) t) = _
    induction t using TensorProduct.inductionOn with
    | add a b ha hb => simp [ha,hb]
    | tmul x y =>
      rw [outer_ρ_tmul, ρ_one, contractRight_tmul, contractRight_tmul, map_smul]⟩

def outerContractLeft (π : SmRep G) (σ : SmRep H) (l : π →ₗ[ℂ] ℂ) :
    ((π.outer σ).pull (.inr G H)).Hom σ :=
  ⟨contractLeft σ l, by
    intro g t
    change contractLeft σ l ((π.outer σ).ρ (1,g) t) = _
    induction t using TensorProduct.inductionOn with
    | add a b ha hb => simp [ha,hb]
    | tmul x y =>
      rw [outer_ρ_tmul, ρ_one, contractLeft_tmul, contractLeft_tmul, map_smul]⟩

variable {π' : SmRep G} {σ' : SmRep H}

lemma isIso_outer_iff (hp : π.Irred) (hs : σ.Irred)
    (hp' : π'.Irred) (hs' : σ'.Irred) :
    (π.outer σ).IsIso (π'.outer σ') ↔ π.IsIso π' ∧ σ.IsIso σ' := by
  refine ⟨?_, fun h => h.1.outer h.2⟩
  rintro ⟨e⟩
  have := hp.nontrivial
  have := hs.nontrivial
  obtain ⟨x,hx⟩ := exists_ne (0 : π)
  obtain ⟨y,hy⟩ := exists_ne (0 : σ)
  have he : e (x ⊗ₜ[ℂ] y) ≠ 0 := (map_ne_zero_iff _ e.injective).mpr (tmul_ne_zero hx hy)
  constructor
  · by_contra hn
    apply he
    apply contractRight_ext (V := π') (W := σ')
    intro m; rw [map_zero]
    let f := ((π'.outerContractRight σ' m).comp (e.toHom.pull (.inl G H))).comp
      (π.outerInl σ y)
    have hf : f = 0 := by_contradiction fun hf => hn (hp.isIso hp' hf)
    exact DFunLike.congr_fun hf x
  · by_contra hn
    apply he
    apply contractLeft_ext (V := π') (W := σ')
    intro l; rw [map_zero]
    let f := ((π'.outerContractLeft σ' l).comp (e.toHom.pull (.inr G H))).comp
      (π.outerInr σ x)
    have hf : f = 0 := by_contradiction fun hf => hn (hs.isIso hs' hf)
    exact DFunLike.congr_fun hf y

end OAI.NumberTheory.Langlands.SmRep
