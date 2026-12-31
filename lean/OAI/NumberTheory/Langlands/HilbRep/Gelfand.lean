module

public import OAI.NumberTheory.Langlands.HilbRepCore
import OAI.NumberTheory.Langlands.GNS
import OAI.NumberTheory.Langlands.HilbRepOps
import OAI.NumberTheory.Langlands.HilbRep.Schur

/-!
# Gelfand trick for multiplicity one

A symmetry fixes diagonal coefficients of certain vectors. Passing to the
conjugate representation and applying Schur's lemma, we manufacture a
nonzero antilinear map preserving every line in the subspace.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.HilbRep

open InnerProductSpace

variable {G : Type*} [Group G] [TopologicalSpace G] {π : HilbRep G}
  {V : Submodule ℂ π} {x y : π}

theorem gelfand (hu : π.Unitary) (hi : π.Irred)
    (p : G →* G) (hc : Continuous p)
    (hp : ∀ v ∈ V, ∀ g, ⟪v,π.ρ ((p g)⁻¹) v⟫_ℂ = ⟪v,π.ρ g v⟫_ℂ)
    (hx : x ∈ V) (hy : y ∈ V) (hn : x ≠ 0) :
    ∃ c : ℂ, y = c • x := by
  let σ := π.conj.comp p hc
  have hs : σ.Unitary := hu.conj.comp p hc
  let J := toDual ℂ π
  have emb {v} (hv : v ∈ V) (hne : v ≠ 0) :
      ∃ e : π →ₗᵢ[ℂ] σ, π.Intertwines σ e ∧ e v = J v := by
    apply embedding_of_coeff hu hs v (J v) (hi.dense_cyclic hne)
    intro g
    change _ = ⟪toDual ℂ π v,π.conj.ρ (p g) (toDual ℂ π v)⟫_ℂ
    rw [conj_ρ,inner_toDual_toDual,hu.inner_left,hp v hv]
  obtain ⟨e,he,hex⟩ := emb hx hn
  let L : σ →L[ℂ] π := e.toContinuousLinearMap.adjoint
  have lx : L (J x) = x := by
    rw [← hex]
    apply ext_inner_right ℂ
    intro w
    exact (e.toContinuousLinearMap.adjoint_inner_left ..).trans (e.inner_map_map ..)
  have line {v} (hv : v ∈ V) : ∃ c : ℂ, L (J v) = c • v := by
    rcases eq_or_ne v 0 with rfl|hne
    · exact ⟨0,by simp⟩
    obtain ⟨f,hf,hfv⟩ := emb hv hne
    have h : σ.Intertwines π L := he.adjoint hu hs
    obtain ⟨c,hc⟩ := Intertwines.exists_scalar (T := L.comp f.toContinuousLinearMap)
      (h.comp hf) hu hi
    rw [← hfv]
    exact ⟨c,DFunLike.congr_fun hc v⟩
  by_contra! h
  have hi : LinearIndependent ℂ ![x,y] :=
    (LinearIndependent.pair_iff' hn).mpr (fun _ => (h _).symm)
  obtain ⟨b,hb⟩ := line hy
  have eqn (c : ℂ) : starRingEnd ℂ c * b = c := by
    obtain ⟨a,ha⟩ := line (V.add_mem hx (V.smul_mem c hy))
    rw [map_add,map_smulₛₗ,map_add,map_smul,lx,hb,smul_add,← mul_smul,← mul_smul] at ha
    obtain ⟨rfl,h⟩ := LinearIndependent.pair_iffₛ.mp hi
      1 (starRingEnd ℂ c * b) a (a*c) (by rw [one_smul]; exact ha)
    simpa using h
  have hb1 : b = 1 := by simpa using eqn 1
  have h := congrArg Complex.im (eqn Complex.I)
  norm_num [hb1] at h

end OAI.NumberTheory.Langlands.HilbRep
