module

public import OAI.NumberTheory.Transcendence.Modularity.CNL.CISpec
public import OAI.NumberTheory.Transcendence.Shared.Serre
import Mathlib.RingTheory.Etale.Kaehler
import OAI.NumberTheory.Transcendence.Geo.Smooth.PD

/-!
# Jacobian bounds for quotients of regular local rings

For any quotient of a formal power series ring over a field, absolute
differential rank at a point bounds coheight plus local embedding
dimension. Here we prove a general version using just the existence of
coordinate derivations on a regular local ring.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.CNL

open Function IsLocalRing Localization Shared
open Localization (AtPrime)

namespace Derivative

universe u

variable (A B K : Type u) [CommRing A] [CommRing B] [Field K]
    [Algebra A K] [Algebra A B] [Algebra B K] [IsScalarTower A B K]

private def restr : Derivation ℤ B K →ₗ[K] Derivation ℤ A K where
  toFun := Derivation.compAlgebraMap A
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

open KaehlerDifferential in
lemma rank_etale [Algebra.FormallyEtale A B] :
    Module.rank K (Derivation ℤ B K) = Module.rank K (Derivation ℤ A K) := by
  have bc := isBaseChange_of_formallyEtale ℤ A B
  apply (LinearEquiv.ofBijective (restr A B K) _).rank_eq
  constructor
  · intro d e he
    have : d.liftKaehlerDifferential = e.liftKaehlerDifferential := by
      apply bc.algHom_ext'
      ext x
      change d.liftKaehlerDifferential (map ℤ ℤ A B (D ℤ A x)) =
        e.liftKaehlerDifferential (map ℤ ℤ A B (D ℤ A x))
      rw [map_D, d.liftKaehlerDifferential_comp_D, e.liftKaehlerDifferential_comp_D]
      exact DFunLike.congr_fun he x
    exact Derivation.ext fun x => by
      rw [← d.liftKaehlerDifferential_comp_D, this, e.liftKaehlerDifferential_comp_D]
  · intro d
    let g := bc.lift d.liftKaehlerDifferential
    refine ⟨g.compDer (D ℤ B), Derivation.ext fun x => ?_⟩
    change g (D ℤ B (algebraMap A B x)) = d x
    rw [← map_D ℤ, bc.lift_eq, d.liftKaehlerDifferential_comp_D]

private lemma factor_deriv (hf : Surjective (algebraMap A B)) (d : Derivation ℤ A K)
    (hd : ∀ x ∈ RingHom.ker (algebraMap A B), d x = 0) :
    d ∈ (restr A B K).range := by
  obtain ⟨g,hg⟩ := ((algebraMap A B).toAddMonoidHom.liftOfSurjective hf).symm.surjective
    ⟨d.toLinearMap.toAddMonoidHom, fun x hx => hd x hx⟩
  have he (x : A) : g (algebraMap A B x) = d x := congrArg (fun z => z.val x) hg
  refine ⟨⟨g.toIntLinearMap, ?_, ?_⟩, Derivation.ext he⟩
  · change g 1 = 0
    rw [← map_one (algebraMap A B), he, Derivation.map_one_eq_zero]
  · intro a b
    change g (a*b) = a • g b + b • g a
    obtain ⟨x,rfl⟩ := hf a
    obtain ⟨y,rfl⟩ := hf b
    rw [← map_mul, he, he, he, IsScalarTower.algebraMap_smul, IsScalarTower.algebraMap_smul,
      Derivation.leibniz]

variable {A}

private def evaluate {ι : Type*} (x : ι → A) :
    Derivation ℤ A K →ₗ[K] (ι → K) where
  toFun d i := d (x i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

open KaehlerDifferential in
lemma jet_deriv (d : Derivation ℤ A K) {I : Ideal A} (hI : RingHom.ker (algebraMap A K) = I) :
    ∃ l : I.Cotangent →ₗ[A] K, ∀ x, l (I.toCotangent x) = d x.val := by
  subst I
  refine ⟨((d.liftKaehlerDifferential.liftBaseChange K).restrictScalars A).comp
    (kerCotangentToTensor ℤ A K), ?_⟩
  intro x
  rw [LinearMap.comp_apply, kerCotangentToTensor_toCotangent, LinearMap.restrictScalars_apply,
    LinearMap.liftBaseChange_tmul, Derivation.liftKaehlerDifferential_comp_D, one_smul]

variable (A)

lemma rank_quotient [IsLocalRing A] [IsNoetherianRing A]
    (hf : Surjective (algebraMap A B))
    (h : RingHom.ker (algebraMap A K) = maximalIdeal A) :
    Module.rank K (Derivation ℤ A K) ≤ (RingHom.ker (algebraMap A B)).cotangentRank +
      Module.rank K (Derivation ℤ B K) := by
  let J := RingHom.ker (algebraMap A B)
  have hj : J ≤ maximalIdeal A := by
    rw [← h, IsScalarTower.algebraMap_eq A B K]
    exact fun a ha => (RingHom.mem_ker.mpr (by rw [RingHom.comp_apply, RingHom.mem_ker.mp ha, map_zero]))
  let M := J.cotangentImage
  let b := Module.finBasis (ResidueField A) M
  choose x hx he using (fun i => Ideal.mem_cotangentImage.mp (b i).property)
  let g := evaluate K (fun i => (x i).val)
  have ker : g.ker ≤ (restr A B K).range := by
    intro d hd
    apply factor_deriv _ _ _ hf
    intro a ha
    obtain ⟨l,hl⟩ := jet_deriv K d h
    have zero : ∀ z : M, l z = 0 := by
      intro z
      have hz : z ∈ Submodule.span A (Set.range b) := by
        rw [← Submodule.restrictScalars_span A (ResidueField A) residue_surjective, b.span_eq]
        exact trivial
      induction hz using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨i,rfl⟩ := hy
        rw [← he i]
        exact (hl _).trans (congrFun (LinearMap.mem_ker.mp hd) i)
      | zero => exact map_zero l
      | add _ _ _ _ h k => rw [Submodule.coe_add, map_add, h, k, add_zero]
      | smul a x _ h => change l (a • x.val) = 0; rw [map_smul, h, smul_zero]
    exact (hl ⟨a,hj ha⟩).symm.trans (zero ⟨_, Ideal.mem_cotangentImage.mpr ⟨_,ha,rfl⟩⟩)
  rw [← g.rank_range_add_rank_ker]
  apply add_le_add
  · refine (g.range.rank_le).trans ?_
    rw [← Module.finrank_eq_rank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  · refine (Submodule.rank_mono ker).trans ?_
    rw [← (restr A B K).rank_range_add_rank_ker]
    exact self_le_add_right _ _

variable {σ : Type u} [Finite σ]

lemma rank_lower (x : σ → A)
    (hx : ∀ y : σ → A, ∃ d : Derivation ℤ A A, ∀ i, d (x i) = y i) :
    Nat.card σ ≤ Module.rank K (Derivation ℤ A K) := by
  classical
  let := Fintype.ofFinite σ
  let g := evaluate K x
  have hr (i : σ) : ∃ D, g D = (fun j => if i = j then 1 else 0) := by
    obtain ⟨d,hd⟩ := hx (fun j => if i = j then 1 else 0)
    refine ⟨(Algebra.linearMap A K).compDer d, funext fun j => ?_⟩
    change algebraMap A K (d (x j)) = _
    simp [hd]
  choose D hD using hr
  have surj : Surjective g := by
    intro y
    refine ⟨∑ i, y i • D i, funext fun j => ?_⟩
    simp [hD]
  refine le_of_eq_of_le ?_ (g.rank_le_of_surjective surj)
  rw [← Module.finrank_eq_rank, Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

lemma bound [IsRegularLocalRing A]
    (x : σ → A) (hx : ∀ y : σ → A, ∃ d : Derivation ℤ A A, ∀ i, d (x i) = y i)
    (hn : ringKrullDim A ≤ Nat.card σ) (hf : Surjective (algebraMap A B))
    (p : Ideal B) [p.IsPrime] (hp : RingHom.ker (algebraMap B K) = p)
    (d : ℕ) (hd : Module.rank K (Derivation ℤ B K) ≤ d) :
    ringKrullDim (B ⧸ p) + embeddingDim (AtPrime p) ≤ d := by
  let q := p.under A
  let := AtPrime.algebraOfLiesOver q p
  have := isNoetherianRing_of_surjective A B _ hf
  have hu (x : p.primeCompl) : IsUnit (algebraMap B K x) :=
    isUnit_iff_ne_zero.mpr (fun h => x.property (hp.le h))
  let : Algebra (AtPrime p) K := (IsLocalization.lift hu).toAlgebra
  have : IsScalarTower B (AtPrime p) K := .of_algebraMap_eq' (IsLocalization.lift_comp hu).symm
  let := ((algebraMap (AtPrime p) K).comp (algebraMap (AtPrime q) (AtPrime p))).toAlgebra
  have : IsScalarTower (AtPrime q) (AtPrime p) K := .of_algebraMap_eq' rfl
  have : IsScalarTower A (AtPrime q) K := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    rw [IsScalarTower.algebraMap_apply (AtPrime q) (AtPrime p), ← IsScalarTower.algebraMap_apply A,
      IsScalarTower.algebraMap_apply A B (AtPrime p), ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]
  have surj : Surjective (algebraMap (AtPrime q) (AtPrime p)) :=
    RingHom.surjectiveOnStalks_of_surjective hf p inferInstance
  have ker : RingHom.ker (algebraMap (AtPrime q) K) = maximalIdeal _ := by
    rw [← AtPrime.eq_maximalIdeal_iff_under_eq,
      Ideal.under, RingHom.comap_ker, ← IsScalarTower.algebraMap_eq, IsScalarTower.algebraMap_eq A B K,
      ← RingHom.comap_ker, hp]
  have rank := rank_quotient (AtPrime q) (AtPrime p) K surj ker
  rw [rank_etale A, rank_etale B (AtPrime p)] at rank
  let r := (RingHom.ker (algebraMap (AtPrime q) (AtPrime p))).cotangentRank
  have hr : Nat.card σ ≤ r + d := by
    exact_mod_cast (rank_lower A K x hx).trans (rank.trans (add_le_add_right hd _))
  rw [← ENat.WithBot.add_le_add_natCast_left_iff (c := r), add_left_comm, ← Nat.cast_add,
    ← Nat.cast_add, ← embeddingDim_eq _ surj]
  have := IsRegularLocalRing.localization A (AtPrime q) q.primeCompl
  rw [← IsRegularLocalRing.dim_eq, IsLocalization.AtPrime.ringKrullDim_eq_height q (AtPrime q)]
  have dim : ringKrullDim (B ⧸ p) ≤ ringKrullDim (A ⧸ q) :=
    ringKrullDim_le_of_surjective (Ideal.quotientMap p (algebraMap A B) le_rfl) (Ideal.quotientMap_surjective hf)
  exact (add_le_add_left dim _).trans ((CohenMacaulay.dim_height_le q).trans
    (hn.trans (Nat.cast_le.mpr hr)))

end Derivative

def CodimBound (A : Type*) [CommRing A] (d : ℕ) : Prop :=
  ∀ p : Ideal A, [p.IsPrime] →
    ringKrullDim (A ⧸ p) + (min 2 (embeddingDim (AtPrime p)) : ℕ) ≤ d

lemma DifferentialBound.codimBound {B : Type} [CommRing B] {d : ℕ} (h : DifferentialBound B d)
    {A σ : Type} [CommRing A] [IsRegularLocalRing A] [Finite σ]
    (x : σ → A) (hx : ∀ y : σ → A, ∃ D : Derivation ℤ A A, ∀ i, D (x i) = y i)
    (hn : ringKrullDim A ≤ Nat.card σ) (f : A →+* B) (hf : Surjective f) : CodimBound B d := by
  intro p _
  rcases h p with hd | hd
  · exact (add_le_add_right (by exact_mod_cast min_le_left ..) _).trans hd
  let := f.toAlgebra
  refine (add_le_add_right (Nat.cast_le.mpr (min_le_right ..)) _).trans
    (Derivative.bound A B (FractionRing (B ⧸ p)) x hx hn hf p ?_ d hd)
  ext
  rw [RingHom.mem_ker, IsScalarTower.algebraMap_apply B (B ⧸ p),
    map_eq_zero_iff _ (IsFractionRing.injective ..),
    Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem]

variable {A : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] {d : ℕ}

lemma CodimBound.dim_le (h : CodimBound A d) : ringKrullDim A ≤ d := by
  obtain ⟨p,hp,-,he⟩ := CohenMacaulay.exists_prime_dim (A := A) bot_ne_top
  rw [← (RingEquiv.quotientBot A).ringKrullDim, ← he]
  exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (h p)

lemma CodimBound.normal (h : CodimBound A d) (cm : CohenMacaulay A) (dim : d ≤ ringKrullDim A) :
    IsDomain A ∧ IsIntegrallyClosed A := by
  apply cm.normal
  intro p hp ht
  have height := IsLocalization.AtPrime.ringKrullDim_eq_height p (AtPrime p)
  apply (CohenMacaulay.normal_iff_regular (by rw [height]; exact_mod_cast ht)).mpr
  rw [regular_iff]
  refine (height_le_embeddingDim _).antisymm ?_
  rw [← WithBot.coe_le_coe, maximalIdeal_height_eq_ringKrullDim, height, WithBot.coe_natCast]
  have := quotient_of_ne_top _ hp.ne_top
  have hi := ((h p).trans dim).trans (cm.localization p).2.ge
  rw [dim_eq (A ⧸ p), ENat.WithBot.add_le_add_natCast_left_iff] at hi
  have hm := Nat.cast_le.mp (hi.trans (show (p.height : WithBot ℕ∞) ≤ (1:ℕ) by exact_mod_cast ht))
  rw [min_eq_right (by omega)] at hi
  exact hi

end OAI.NumberTheory.Transcendence.Modularity.CNL
