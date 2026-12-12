module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.AdequacyDefs
import OAI.NumberTheory.Transcendence.Groups.VecDescent
import OAI.NumberTheory.Transcendence.Groups.RSys.Sub

/-! Proof of adequacy for subspaces and morphisms. -/

public section

namespace OAI.NumberTheory.Transcendence.Groups.RSys
open MumfordTate Deep Arith.Local Matrix

variable {K : IntermediateField ℚ ℂ}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable {X : Sys K n} {Y : Sys K m}

lemma matStable_et_iff (hx : X.Etale)
    (p : Nat.Primes) (σ) (B : Submodule ℚ (n → ℚ)) :
    MatStable (X.T (.et p σ)).val (vecSpan (algebraMap ℚ ℂ) B) ↔
      MatStable (X.rhoAdic p σ).val (vecSpan (algebraMap ℚ ℚ_[p]) B) := by
  rw [T_et, ← hx.map_rhoAdic]
  rw [← matStable_vecSpan_iff (stdEmb p), vecSpan_vecSpan,
    Subsingleton.elim ((stdEmb p).comp (algebraMap ℚ ℚ_[p])) (algebraMap ℚ ℂ)]
  rfl

lemma matStable_pad_iff (p : Nat.Primes) (ι) (B : Submodule ℂ (n → ℂ)) :
    MatStable (X.T (.pad p ι)).val B ↔
      B.map (X.pp p ι).val.mulVecLin = X.dRSub B := by
  rw [matStable_iff_glSub, ← (glSub X.P).injective.eq_iff, ← glSub_mul]
  rfl

variable [NumberField K]

lemma matStable_pad_native (hx : X.IsDeRham)
    {B : Submodule ℚ (n → ℚ)} {D : Submodule K (n → K)}
    (hd : X.dRSub (vecSpan (algebraMap ℚ ℂ) B) = vecSpan (algebraMap K ℂ) D)
    (p : Nat.Primes) (ι) :
    MatStable (X.T (.pad p ι)).val (vecSpan (algebraMap ℚ ℂ) B) ↔
      (vecSpan (algebraMap ℚ (BD p)) B).map (X.ppD p ι).val.mulVecLin =
        vecSpan (toBD K ι) D := by
  rw [matStable_pad_iff, hd, ← (vecSpan_injective (pEmbed p ι)).eq_iff,
    vecSpan_map, hx.ppD_val, vecSpan_vecSpan, vecSpan_vecSpan,
    Subsingleton.elim ((pEmbed p ι).comp (algebraMap ℚ (BD p))) (algebraMap ℚ ℂ)]
  rw [show (pEmbed p ι).comp (toBD K ι) = algebraMap K ℂ from
    RingHom.ext (pEmbed_toBD K ι)]

lemma RealizationSubspace.isSub (hx : X.IsDeRham) {B D}
    (h : X.RealizationSubspace B D) : X.IsSub (vecSpan (algebraMap ℚ ℂ) B) where
  defined := definedOver_vecSpan _
  defined_dR := by rw [dRSub, h.arch]; exact definedOver_vecSpan D
  stable
    | .hod x => h.hod x
    | .et p σ => (matStable_et_iff hx.etale p σ B).mpr (h.et p σ)
    | .pad p ι => (matStable_pad_native hx h.arch p ι).mpr (h.pad p ι)

lemma isSub_native_iff (hx : X.IsDeRham) (U : Submodule ℂ (n → ℂ)) :
    X.IsSub U ↔ ∃ B D, X.RealizationSubspace B D ∧ vecSpan (algebraMap ℚ ℂ) B = U := by
  constructor
  · intro h
    obtain ⟨B,rfl⟩ := definedOver_iff_exists_vecSpan.mp h.defined
    obtain ⟨D,hd⟩ := definedOver_iff_exists_vecSpan.mp h.defined_dR
    exact ⟨B,D,⟨fun x => h.stable (.hod x),
      fun p σ => (matStable_et_iff hx.etale p σ B).mp (h.stable _), hd.symm,
      fun p ι => (matStable_pad_native hx hd.symm p ι).mp (h.stable _)⟩,rfl⟩
  · rintro ⟨_,_,h,rfl⟩
    exact h.isSub hx

omit [NumberField K] in
private lemma et_iff_native (hx : X.Etale) (hy : Y.Etale) (B : Matrix m n ℚ)
    (p : Nat.Primes) (σ) :
    B.map (algebraMap ℚ ℂ) * (X.rho p σ).val =
      (Y.rho p σ).val * B.map (algebraMap ℚ ℂ) ↔
    B.map (algebraMap ℚ ℚ_[p]) * (X.rhoAdic p σ).val =
      (Y.rhoAdic p σ).val * B.map (algebraMap ℚ ℚ_[p]) := by
  rw [← hx.map_rhoAdic, ← hy.map_rhoAdic,
    ← (Matrix.map_injective (stdEmb p).injective).eq_iff]
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_map,
    show stdEmb p ∘ algebraMap ℚ _ = algebraMap ℚ ℂ from funext (map_ratCast _)]
  rfl

lemma RealizationHom.isHom (hx : X.IsDeRham) (hy : Y.IsDeRham) {B D}
    (h : X.RealizationHom Y B D) : X.IsHom Y (B.map (algebraMap ℚ ℂ)) := by
  have hd := (X.dR_eq_iff Y).mpr h.arch
  rw [isHom_sys_iff, isRationalPoint_matrix_iff_range,
    isRationalPoint_matrix_iff_range, hd]
  refine ⟨⟨B,rfl⟩,⟨D,rfl⟩,h.hod,
    fun p σ => (et_iff_native hx.etale hy.etale B p σ).mpr (h.et p σ), fun p ι => ?_⟩
  have hp := congrArg (fun A => A.map (pEmbed p ι)) (h.pad p ι)
  rwa [Matrix.map_mul, Matrix.map_mul, hx.ppD_val, hy.ppD_val, Matrix.map_map,
    Matrix.map_map, show pEmbed p ι ∘ toBD K ι = algebraMap K ℂ from funext (pEmbed_toBD K ι),
    show pEmbed p ι ∘ algebraMap ℚ _ = algebraMap ℚ ℂ from funext (map_ratCast _)] at hp

lemma isHom_native_iff (hx : X.IsDeRham) (hy : Y.IsDeRham) (f : Matrix m n ℂ) :
    X.IsHom Y f ↔ ∃ B D, X.RealizationHom Y B D ∧ B.map (algebraMap ℚ ℂ) = f := by
  constructor
  · intro h
    obtain ⟨B,rfl⟩ := isRationalPoint_matrix_iff_range.mp h.rat
    obtain ⟨D,hd⟩ := isRationalPoint_matrix_iff_range.mp h.rat_dR
    exact ⟨B,D,⟨fun x => h.comm (.hod x),
      fun p σ => (et_iff_native hx.etale hy.etale B p σ).mp (h.rho_comm p σ),
      (dR_eq_iff ..).mp hd.symm, h.ppD_comm hx hy rfl hd⟩, rfl⟩
  · rintro ⟨_,_,h,rfl⟩
    exact h.isHom hx hy

theorem adequacy : AdequacyTheorem :=
  ⟨fun h => isSub_native_iff h, fun h h' => isHom_native_iff h h'⟩

end OAI.NumberTheory.Transcendence.Groups.RSys
