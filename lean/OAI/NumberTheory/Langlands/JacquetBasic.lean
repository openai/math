module

public import OAI.NumberTheory.Langlands.BZ.ParabolicBasic
public import OAI.NumberTheory.Langlands.SmRep.IsCoinv
public import OAI.NumberTheory.Langlands.SmRep.CoinvBasic
public import OAI.NumberTheory.Langlands.SmRep.TwistBasic
import OAI.NumberTheory.Langlands.Decompose

/-!
# Jacquet projection, universal property and cuspidality
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

open Langlands

open Langlands.MGL
variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {n : ℕ} (a b : ℕ) (h : a + b = n)
variable {π π' : SmRep (MGL n K)} {σ : SmRep (MGL a K × MGL b K)}

local notation "U" => Blocks.unipotent (Blocks.bin a b h) K
local notation "J" => jacquet a b h
local notation "j" => jacquetProj a b h
local notation "D" => block₂ a b h

omit [LocalFld K] [IsUltrametricDist K] in
lemma normalizes_blockHom :
    SmRep.Normalizes (U).subtypeₜ 1 (blockHom (K := K) a b h) := by
  intro m u
  have hu := (Blocks.bin a b h).conj_mem_unipotent (block₂_mem_parabolic h m) u.property
  refine ⟨⟨_, hu⟩, ?_, rfl⟩
  change D m * u.val = (D m * u.val * (D m)⁻¹) * D m
  rw [inv_mul_cancel_right]

lemma isCoinv_jacquetProj (π : SmRep (MGL n K)) :
    π.IsCoinv (U).subtypeₜ 1 (j π) :=
  π.coinv_isCoinv (normalizes_blockHom a b h)

section Linear

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable (p : π →ₗ[ℂ] V)
-- Avoid local notation in binder types of variable declarations
variable (hp : ∀ u ∈ (Blocks.bin a b h).unipotent K, ∀ x, p (π.ρ u x) = p x)

/-- Descend an invariant linear map to Jacquet module. -/
def jacquetLift : (J π) →ₗ[ℂ] V :=
  (isCoinv_jacquetProj a b h π).desc p fun u x =>
    (hp u u.property x).trans (one_smul ℂ _).symm

@[simp] lemma jacquetLift_proj (x : π) :
    jacquetLift a b h p hp (j π x) = p x := by
  apply SmRep.IsCoinv.desc_apply

include hp in
lemma eq_zero_of_jacquetProj_eq_zero {x : π} (hx : j π x = 0) : p x = 0 := by
  rw [← jacquetLift_proj a b h p hp x, hx, map_zero]

end Linear

section Equivariant

variable (p : π →ₗ[ℂ] σ)
variable (hu : ∀ u ∈ (Blocks.bin a b h).unipotent K, ∀ x, p (π.ρ u x) = p x)
variable (hm : ∀ m x, p (π.ρ (block₂ a b h m) x) =
  (deltaHalf m : ℂ) • σ.ρ m (p x))

/-- Descend an equivariant map. -/
def jacquetDesc : (J π).Hom σ where
  toLinearMap := jacquetLift a b h p hu
  comm' m y := by
    obtain ⟨x, rfl⟩ := jacquetProj_surjective a b h π y
    apply smul_right_injective σ (Units.ne_zero (deltaHalf m))
    dsimp only
    rw [← map_smul, ← jacquetProj_block, jacquetLift_proj, jacquetLift_proj, hm]

@[simp] lemma jacquetDesc_proj (x : π) :
    jacquetDesc a b h p hu hm (j π x) = p x :=
  jacquetLift_proj a b h p hu x

include hm in
lemma jacquet_isIso_of_isCoinv (hp : π.IsCoinv (U).subtypeₜ 1 p) :
    (J π).IsIso σ := by
  let e := (isCoinv_jacquetProj a b h π).equiv hp
  have he (x : π) : e (j π x) = p x :=
    SmRep.IsCoinv.equiv_apply _ hp x
  refine ⟨⟨e, fun m y => ?_⟩⟩
  obtain ⟨x, rfl⟩ := jacquetProj_surjective a b h π y
  apply smul_right_injective σ (Units.ne_zero (deltaHalf m))
  dsimp only
  rw [← map_smul, ← jacquetProj_block, he, he, hm]

end Equivariant

/-- Functoriality. -/
def jacquetMap (f : π.Hom π') : (J π).Hom (J π') :=
  (f.coinv (U).subtypeₜ 1 (blockHom a b h)).twist deltaHalf⁻¹

@[simp] lemma jacquetMap_proj (f : π.Hom π') (x : π) :
    jacquetMap a b h f (j π x) = j π' (f x) := rfl

lemma jacquetMap_surjective {f : π.Hom π'} (hf : Function.Surjective f) :
    Function.Surjective (jacquetMap a b h f) := by
  intro y
  obtain ⟨x, rfl⟩ := jacquetProj_surjective a b h π' y
  obtain ⟨x, rfl⟩ := hf x
  exact ⟨_, jacquetMap_proj a b h f x⟩

lemma _root_.OAI.NumberTheory.Langlands.SmRep.IsIso.jacquet (e : π.IsIso π') : (J π).IsIso (J π') :=
  (e.coinv (U).subtypeₜ 1 (blockHom a b h)).twist deltaHalf⁻¹

lemma jacquetMap_id (π : SmRep (MGL n K)) :
    jacquetMap a b h (.id π) = .id _ := by
  ext y
  obtain ⟨x, rfl⟩ := jacquetProj_surjective a b h π y
  rw [jacquetMap_proj]
  rfl

lemma jacquetMap_comp {π'' : SmRep (MGL n K)} (g : π'.Hom π'') (f : π.Hom π') :
    jacquetMap a b h (g.comp f) = (jacquetMap a b h g).comp (jacquetMap a b h f) := by
  ext y
  obtain ⟨x, rfl⟩ := jacquetProj_surjective a b h π y
  change _ = jacquetMap a b h g (jacquetMap a b h f (j π x))
  rw [jacquetMap_proj, jacquetMap_proj, jacquetMap_proj]
  rfl

lemma Cuspidal.jacquet (hc : Cuspidal π) (ha : 0 < a) (hb : 0 < b) : Subsingleton (J π) := by
  by_contra hn
  have := not_subsingleton_iff_nontrivial.mp hn
  obtain ⟨y, hy⟩ := exists_ne (0 : J π)
  obtain ⟨q, hq⟩ := Module.Projective.exists_dual_eq_one ℂ hy
  have he : q.comp (j π) = 0 := hc a b h ha hb _ fun u hu x => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, jacquetProj_unipotent _ _ _ _ hu]
  obtain ⟨x, rfl⟩ := jacquetProj_surjective a b h π y
  exact zero_ne_one ((DFunLike.congr_fun he x).symm.trans hq)

lemma cuspidal_iff_jacquet :
    Cuspidal π ↔ ∀ a' b' (h' : a' + b' = n), 0 < a' → 0 < b' →
      Subsingleton (jacquet a' b' h' π) := by
  refine ⟨fun hc a' b' h' => hc.jacquet a' b' h', fun hc a' b' h' ha hb p hp => ?_⟩
  have := hc a' b' h' ha hb
  ext x
  exact eq_zero_of_jacquetProj_eq_zero a' b' h' p hp (Subsingleton.elim _ _)

local notation "P" => Blocks.parabolic (Blocks.bin a b h) K
local notation "res" => SmRep.pull π (Subgroup.subtypeₜ P)
local notation "infl" => inflate h σ

private def jacquetPre (f : (J π).Hom σ) : (res).Hom infl where
  toLinearMap := f.toLinearMap.comp (j π)
  comm' p x := by
    change f (j π (π.ρ p x)) = (infl).ρ p (f (j π x))
    rw [jacquetProj_parabolic, inflate_ρ, map_smul, f.comm]

private def inflateDesc (q : (res).Hom infl) : (J π).Hom σ :=
  jacquetDesc a b h q.toLinearMap
    (by
      intro u hu x
      let p : P := ⟨u, (Blocks.bin a b h).unipotent_le_parabolic hu⟩
      have hm := (mem_bin_unipotent_iff_proj₂ h p).mp hu
      change q ((res).ρ p x) = q x
      rw [q.comm, inflate_ρ, hm, map_one, Units.val_one, one_smul, SmRep.ρ_one])
    (by
      intro m x
      let p : P := ⟨D m, block₂_mem_parabolic h m⟩
      change q ((res).ρ p x) = _ • σ.ρ m (q x)
      have hm : proj₂ a b h p = m := proj₂_block₂ h m
      rw [q.comm, inflate_ρ, hm])

private lemma inflateDesc_proj (q : (res).Hom infl) (x : π) :
    inflateDesc a b h q (j π x) = q x := by
  unfold inflateDesc
  rw [jacquetDesc_proj]; rfl

/-- Universal property in terms of inflation. -/
@[no_expose]
def jacquetHomEquiv :
    (J π).Hom σ ≃ₗ[ℂ] (res).Hom infl where
  toFun := jacquetPre a b h
  invFun := inflateDesc a b h
  left_inv f := by
    ext y
    obtain ⟨x, rfl⟩ := jacquetProj_surjective a b h π y
    rw [inflateDesc_proj]
    rfl
  right_inv q := by
    ext x; exact inflateDesc_proj a b h q x
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

lemma jacquetHomEquiv_apply (f : (J π).Hom σ) (x : π) :
    jacquetHomEquiv a b h f x = f (j π x) := by rfl

lemma jacquetHomEquiv_symm_proj (q : (res).Hom infl) (x : π) :
    (jacquetHomEquiv a b h).symm q (j π x) = q x :=
  inflateDesc_proj a b h q x

end OAI.NumberTheory.Langlands.BZ
