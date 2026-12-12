module

public import OAI.NumberTheory.Transcendence.MumfordTate.G.BaseDefs
public import OAI.NumberTheory.Transcendence.Groups.RSys.Match

/-!
# Conjugate systems

Closure properties. The étale transport operators are ℓ-adic and
intertwine Galois, independently of any comparison hypothesis.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate

open Matrix Groups

variable {geo : GeoPred} {σ : GalC} {K L : IntermediateField ℚ ℂ}
variable {n : Type} [DecidableEq n] [Fintype n]
variable {X : Sys K n} {Y : Sys L n} {c : Nat.Primes → GL n ℂ}

lemma ConjugateBase.tensorClosed (hc : (geo ⊥).TensorClosed) (σ : GalC) :
    (ConjugateBase (K := K) (L := L) geo σ).TensorClosed where
  unit := ⟨_, hc.unit, rfl, rfl, fun _ => rfl⟩
  sum := by
    rintro _ _ _ _ _ _ _ _ _ _ _ _ ⟨_, h, rfl, rfl, e⟩ ⟨_, h', rfl, rfl, e'⟩
    exact ⟨_, hc.sum h h', rfl, rfl, fun _ => by simp only [e, e', RSys.sum_rho]⟩
  tens := by
    rintro _ _ _ _ _ _ _ _ _ _ _ _ ⟨_, h, rfl, rfl, e⟩ ⟨_, h', rfl, rfl, e'⟩
    exact ⟨_, hc.tens h h', rfl, rfl, fun _ => by simp only [e, e', RSys.tens_rho]⟩
  dual := by
    rintro _ _ _ _ _ _ ⟨_, h, rfl, rfl, e⟩
    exact ⟨_, hc.dual h, rfl, rfl, fun _ => by simp only [e, RSys.dual_rho]⟩

namespace SysConjugate

lemma tensorClosed (hc : (geo ⊥).TensorClosed) (σ : GalC) :
    (SysConjugate (K := K) (L := L) geo σ).TensorClosed :=
  (ConjugateBase.tensorClosed hc σ).matches _

lemma of_base (K L : IntermediateField ℚ ℂ) (σ : GalC) {Z : Sys ⊥ n} (hz : geo ⊥ Z) :
    SysConjugate (K := K) (L := L) geo σ
      (Z.base bot_le) (Z.base bot_le) (fun ℓ => Z.rho ℓ (resBot σ)) :=
  .of ⟨Z, hz, rfl, rfl, fun _ => rfl⟩

lemma base (h : SysConjugate geo σ X Y c) {K' L' : IntermediateField ℚ ℂ}
    (hK : K ≤ K') (hL : L ≤ L') :
    SysConjugate geo σ (X.base hK) (Y.base hL) c := by
  refine h.restrict hK hL _ _ id ?_
  rintro _ _ _ _ _ _ ⟨Z, hz, rfl, rfl, he⟩
  exact .of ⟨Z, hz, Z.base_base bot_le hK, Z.base_base bot_le hL, he⟩

lemma geo_left [NumberField K] (h : SysConjugate geo σ X Y c) (hc : GeoClosed geo) :
    geo K X := by
  refine h.fst (hc.tens K) ?_
  rintro _ _ _ _ _ _ ⟨_, hz, rfl, -⟩
  exact hc.base hz bot_le

lemma geo_right [NumberField L] (h : SysConjugate geo σ X Y c) (hc : GeoClosed geo) :
    geo L Y := by
  refine h.snd (hc.tens L) ?_
  rintro _ _ _ _ _ _ ⟨_, hz, -, rfl, -⟩
  exact hc.base hz bot_le

variable (het : AllRat geo (fun _ _ _ Z => Z.Etale))
include het

lemma symm (h : SysConjugate geo σ X Y c) :
    SysConjugate geo σ⁻¹ Y X c⁻¹ := by
  refine h.swap ?_
  rintro _ _ _ _ _ _ ⟨Z, hz, rfl, rfl, he⟩
  refine .of ⟨Z, hz, rfl, rfl, fun ℓ => ?_⟩
  rw [Pi.inv_apply, he, show resBot σ⁻¹ = (resBot σ)⁻¹ from Subtype.ext (map_inv galCRes _)]
  exact (map_inv ((het Z hz).rhoHom ℓ) _).symm

lemma adic (h : SysConjugate geo σ X Y c) (ℓ : Nat.Primes) :
    ∃ g : GL n ℚ_[ℓ], GeneralLinearGroup.map (Arith.Local.stdEmb ℓ) g = c ℓ := by
  let := (Arith.Local.stdEmb ℓ).toAlgebra
  suffices IsRationalPoint ℚ_[ℓ] (c ℓ).val from
    isRationalPoint_gl_iff_range.mp (isRationalPoint_gl_iff.mpr this)
  induction h with
  | of h =>
    obtain ⟨Z, hz, -, -, he⟩ := h
    rw [he, ← isRationalPoint_gl_iff, isRationalPoint_gl_iff_range]
    exact ⟨_, (het Z hz).map_rhoAdic ℓ _⟩
  | mono _ hm _ hg ih =>
    apply (hm.snd.rat.of_rat _).mat_cancel_left hg
    rw [← hm.comm]
    exact ih.mat_mul (hm.fst.rat.of_rat _)
  | epi _ hm hf _ ih =>
    apply (hm.fst.rat.of_rat _).mat_cancel_right hf
    rw [hm.comm]
    exact (hm.snd.rat.of_rat _).mat_mul ih

lemma intertwine (h : SysConjugate geo σ X Y c) (ℓ) {τ : GK K} {τ' : GK L}
    (he : galCRes σ * τ.val = τ'.val * galCRes σ) :
    c ℓ * X.rho ℓ τ = Y.rho ℓ τ' * c ℓ := by
  induction h with
  | of h =>
    obtain ⟨Z, hz, rfl, rfl, hc⟩ := h
    rw [hc, RSys.base_rho, RSys.base_rho, ← (het Z hz).map_mul, ← (het Z hz).map_mul]
    exact congrArg (Z.rho ℓ) (Subtype.ext he)
  | mono _ hm _ hg ih =>
    rw [Units.ext_iff, Units.val_mul, Units.val_mul] at ih ⊢
    refine mat_cancel_left hg ?_
    rw [msq_mul (hm.comm ℓ).symm (hm.fst.rho_comm ℓ τ),
        msq_mul (hm.snd.rho_comm ℓ τ') (hm.comm ℓ).symm, ih]
  | epi _ hm hf _ ih =>
    rw [Units.ext_iff, Units.val_mul, Units.val_mul] at ih ⊢
    refine mat_cancel_right hf ?_
    rw [← msq_mul (hm.comm ℓ).symm (hm.fst.rho_comm ℓ τ),
        ← msq_mul (hm.snd.rho_comm ℓ τ') (hm.comm ℓ).symm, ih]

end SysConjugate
end OAI.NumberTheory.Transcendence.MumfordTate
