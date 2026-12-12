module

public import OAI.NumberTheory.Transcendence.Arith.Artin.Euler
public import OAI.NumberTheory.Transcendence.Arith.Artin.GaloisAPI
public import OAI.NumberTheory.Transcendence.Arith.Local.PointedFrob
public import OAI.NumberTheory.Transcendence.Arith.Place.QBot

/-!
# Gross ranks

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

section
variable {k G : Type} [Field k] [Group G] [TopologicalSpace G]
  (A B C : Artin k G)

theorem rho_bijective (g : G) : Function.Bijective (A.ρ g) :=
  (Module.End.isUnit_iff _).mp ((Group.isUnit g).map A.ρ)

theorem map_invariants_conj (σ : G) {H J : Subgroup G}
    (h : ∀ g, g ∈ H ↔ MulAut.conj σ g ∈ J) :
    (A.invariants H).map (A.ρ σ) = A.invariants J := by
  have hb := A.rho_bijective σ
  ext y
  obtain ⟨x,rfl⟩ := hb.surjective y
  simp only [Submodule.mem_map, hb.injective.eq_iff, exists_eq_right, mem_invariants]
  symm
  rw [(MulAut.conj σ).surjective.forall]
  exact forall_congr' fun g => by
    rw [← h, ← rho_mul_apply, MulAut.conj_apply, inv_mul_cancel_right,
      rho_mul_apply, hb.injective.eq_iff]

def invariantsConj (σ : G) {H J : Subgroup G}
    (h : ∀ g, g ∈ H ↔ MulAut.conj σ g ∈ J) :
    A.invariants H ≃ₗ[k] A.invariants J :=
  (LinearEquiv.ofBijective _ (A.rho_bijective σ)).ofSubmodules _ _
    (A.map_invariants_conj σ h)

variable (H : Subgroup G)

theorem invariants_rank :
    Module.finrank k (A.invariants H) = (triv k H).pair (A.restrict H) :=
  (pair_triv (A.restrict H)).symm


theorem invariants_top_iff : A.invariants H = ⊤ ↔ H ≤ A.ρ.ker := by
  refine ⟨fun he g hg => LinearMap.ext fun x =>
    (A.mem_invariants _).mp (he.symm ▸ Submodule.mem_top) g hg,
    fun h => invariants_restrict_of_le_ker A h⟩

variable [IsTopologicalGroup G] [CompactSpace H] [CharZero k]

theorem isAdditive_invariants :
    IsAdditive (fun A : Artin k G => Module.finrank k (A.invariants H)) where
  base := by rw [invariants_rank]; exact pair_null_right _
  congr e := by
    rw [invariants_rank, invariants_rank]
    exact pair_congr_right _ (by ext; simp [e])
  prod A B := by
    rw [invariants_rank, invariants_rank, invariants_rank]
    exact pair_prod_right _ (A.restrict H) (B.restrict H)

theorem invariants_rank_dual :
    Module.finrank k (A.dual.invariants H) = Module.finrank k (A.invariants H) :=
  invariants_dual (A.restrict H)

theorem invariants_rank_baseChange (L : Type) [Field L] [Algebra k L] :
    Module.finrank L ((A.baseChange L).invariants H) = Module.finrank k (A.invariants H) :=
  letI : CharZero L := (RingHom.charZero_iff (algebraMap k L).injective).mp inferInstance
  invariants_baseChange (A.restrict H) L

end

open Arith Local

variable {k : Type} [Field k] {K : IntermediateField ℚ ℂ} [NumberField K]
  (A B : Artin k (GK K)) (v : FinPlace K) (p : ℕ)

theorem localRank_finPlace {ℓ : ℕ} [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ) :
    A.localRank (finPlace K ι) = Module.finrank k (A.invariants (decompAt K ι)) :=
  let ⟨_,h⟩ := conjFrob_pointAt K ι
  (A.invariantsConj _ h.decomp).finrank_eq.symm

theorem localRank_le : A.localRank v ≤ A.dim := Submodule.finrank_le _

theorem localRank_eq_dim :
    A.localRank v = A.dim ↔ decompGroup v ≤ A.ρ.ker := by
  rw [← invariants_top_iff, localRank, dim]
  exact ⟨Submodule.eq_top_of_finrank_eq, fun h => by rw [h, finrank_top]⟩

variable {p} in
theorem r_Q [Fact p.Prime] (A : Artin k (GK ⊥)) (ι : qbar →+* Qpbar p) :
    A.r p = Module.finrank k (A.invariants (decompAt ⊥ ι)) := by
  rw [← A.localRank_finPlace, r, pPlaces_bot, Finset.sum_singleton]
  congr 1
  have : finPlace ⊥ ι ∈ pPlaces (⊥ : IntermediateField ℚ ℂ) p :=
    (mem_pPlaces ..).mpr (resPrime_finPlace ..)
  rwa [pPlaces_bot, Finset.mem_singleton, eq_comm] at this


variable [CharZero k]

theorem isAdditive_localRank : IsAdditive (fun A : Artin k (GK K) => A.localRank v) :=
  isAdditive_invariants _

@[simp] theorem localRank_null : (null k (GK K)).localRank v = 0 :=
  (isAdditive_localRank v).base

@[simp] theorem localRank_prod :
    (A.prod B).localRank v = A.localRank v + B.localRank v := (isAdditive_localRank v).prod A B

@[simp] theorem localRank_dual :
    A.dual.localRank v = A.localRank v := A.invariants_rank_dual _

@[simp] theorem localRank_baseChange (L : Type) [Field L] [Algebra k L] :
    (A.baseChange L).localRank v = A.localRank v := A.invariants_rank_baseChange _ _

variable {A B} in
theorem localRank_congr (h : A.character = B.character) :
    A.localRank v = B.localRank v := (isAdditive_localRank v).congr h

theorem isAdditive_sum_localRank (S : Finset (FinPlace K)) :
    IsAdditive (fun A : Artin k (GK K) => ∑ w ∈ S, A.localRank w) where
  base := by simp
  congr e := by simp only [localRank_congr _ e]
  prod _ _ := by simp only [localRank_prod, Finset.sum_add_distrib]

theorem isAdditive_r : IsAdditive (fun A : Artin k (GK K) => A.r p) :=
  isAdditive_sum_localRank _

@[simp] theorem r_null : (null k (GK K)).r p = 0 :=
  (isAdditive_r p).base

@[simp] theorem r_prod : (A.prod B).r p = A.r p + B.r p :=
  (isAdditive_r p).prod A B

@[simp] theorem r_dual : A.dual.r p = A.r p := by simp [r]


@[simp] theorem r_baseChange (L : Type) [Field L] [Algebra k L] :
    (A.baseChange L).r p = A.r p := by simp [r]

variable {A B} in
theorem r_congr (h : A.character = B.character) : A.r p = B.r p :=
  (isAdditive_r p).congr h

@[simp] theorem Irr.r_dual (i : Irr k (GK K)) : i.dual.rep.r p = i.rep.r p := by
  rw [← Artin.r_dual i.rep]
  exact r_congr p i.dual.character_rep

@[simp] theorem Irr.r_ofRep (h : A.Irred) : (ofRep A h).rep.r p = A.r p :=
  r_congr p (ofRep A h).character_rep

theorem r_pos_iff :
    0 < A.r p ↔ ∃ i : Irr k (GK K), 0 < A.mult i ∧ 0 < i.rep.r p := by
  constructor
  · contrapose!
    intro h
    exact A.of_constituents (fun B => B.r p ≤ 0) (by simp)
      (fun _ _ ha hb => by rw [r_prod]; omega)
      (fun _ _ e ha => by rwa [← r_congr p e])
      (fun i hi => h i ((A.mem_constituents i).mp hi))
  · rintro ⟨i,hm,h⟩
    obtain ⟨B,⟨e⟩⟩ := i.irred.split hm
    rw [← r_congr p e.character, r_prod]
    exact Nat.add_pos_left h _

end Artin

end OAI.NumberTheory.Transcendence
