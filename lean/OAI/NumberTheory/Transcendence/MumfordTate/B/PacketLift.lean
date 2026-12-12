module

public import OAI.NumberTheory.Transcendence.MumfordTate.B.PacketTest
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Basic
import OAI.NumberTheory.Transcendence.Groups.RSys.Rational
import OAI.NumberTheory.Transcendence.Groups.BotTwist
import OAI.NumberTheory.Transcendence.Groups.RationalPoint

/-!
# Lifting discrepant tests

Raw samples (before clearing denominators and framing).
We only require that the Galois defects admit an identity operator
whose image the tested archimedean rows kill. Such a sample survives
lifting along any subquotient presentation.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.B
open Matrix
open Function (Injective Surjective)
open Groups

@[expose] public section

/-- Complex inclusions on slots and Tate comparison scalars. -/
structure Scope (p : Nat.Primes) where
  j : (qbar →+* PadicAlgCl p) → (ℚ_[p] →+* ℂ)
  t : (qbar →+* PadicAlgCl p) → ℂ

variable {p : Nat.Primes} {T U : Type} [Fintype T] [DecidableEq T] [Fintype U] [DecidableEq U]

/-- Unframed test. -/
structure Raw (e : Scope p) (χ : GK ⊥ → ℂ) (X : Sys ⊥ T) where
  r : ℕ
  pos : 0 < r
  even : Even r
  v : T → ℂ
  K : Matrix T T ℂ
  M : Matrix Windows T ℂ
  A : ℂ
  ne : A ≠ 0
  α : ℂ
  c : ℤ_[p]
  apart : ¬∃ q : ℚ, (q:ℚ_[p]) = c ∧ (q:ℂ) = α
  vrat : IsRationalPoint ℚ v
  krat : IsRationalPoint ℚ K
  mrat : IsRationalPoint ℚ M
  onto : Surjective M.mulVec
  arch : M *ᵥ (X.P.val *ᵥ v) = A • readings α
  kill : M * X.P.val * K = 0
  pad (ι) : M *ᵥ ((X.pp p ι).val *ᵥ v) = e.t ι ^ r • readings (e.j ι c)
  defect (σ) :
    K *ᵥ ((X.rho p σ).val *ᵥ v - χ σ ^ r • v) = (X.rho p σ).val *ᵥ v - χ σ ^ r • v

end

namespace Raw

variable {p : Nat.Primes} {T U : Type} [Fintype T] [DecidableEq T] [Fintype U] [DecidableEq U]
variable {X : Sys ⊥ T} {Y : Sys ⊥ U} {e : Scope p} {χ : GK ⊥ → ℂ}

lemma comm (f : Matrix U T ℂ) :
    X.dR Y f * X.P.val = Y.P.val * f := by
  rw [RSys.dR, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]


lemma mono {f : Matrix U T ℂ} (hf : X.IsHom Y f) (hi : Injective f.mulVec)
    (u : Raw e χ X) : Nonempty (Raw e χ Y) := by
  have idr : Injective (X.dR Y f).mulVec :=
    minj_mul (minj_mul (mbij_gl _).1 hi) (mbij_gl _).1
  obtain ⟨b,hb,bf⟩ := hf.rat.exists_leftInverse hi
  obtain ⟨d,hd,df⟩ := (isRationalPoint_bot.mp hf.rat_dR).exists_leftInverse idr
  refine ⟨{
    u with
    v := f *ᵥ u.v
    K := f * u.K * b
    M := u.M * d
    vrat := hf.rat.mulVec u.vrat
    krat := (hf.rat.mat_mul u.krat).mat_mul hb
    mrat := u.mrat.mat_mul hd
    onto := msurj_mul u.onto (msurj_of_rightInverse df)
    arch := ?_
    kill := ?_
    pad := ?_
    defect := ?_
  }⟩
  · rw [mulVec_mulVec _ _ f, ← comm (X := X), mulVec_mulVec,
      ← Matrix.mul_assoc, Matrix.mul_assoc u.M d, df, Matrix.mul_one,
      ← mulVec_mulVec, u.arch]
  · simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ Y.P.val, ← comm (X := X), ← Matrix.mul_assoc,
      Matrix.mul_assoc u.M d, df, Matrix.mul_one, u.kill, Matrix.zero_mul]
  · intro ι
    rw [mulVec_mulVec _ _ f, ← hf.pp_comm, mulVec_mulVec, ← Matrix.mul_assoc,
      Matrix.mul_assoc u.M d, df, Matrix.mul_one, ← mulVec_mulVec, u.pad]
  · intro σ
    rw [mulVec_mulVec, ← hf.rho_comm, ← mulVec_mulVec u.v, ← mulVec_smul, ← mulVec_sub,
      mulVec_mulVec _ _ f, Matrix.mul_assoc _ b, bf, Matrix.mul_one,
      ← mulVec_mulVec, u.defect]

lemma epi {f : Matrix U T ℂ} (hf : X.IsHom Y f) (hs : Surjective f.mulVec)
    (u : Raw e χ Y) : Nonempty (Raw e χ X) := by
  have sdr : Surjective (X.dR Y f).mulVec :=
    msurj_mul (msurj_mul (mbij_gl _).2 hs) (mbij_gl _).2
  obtain ⟨b,hb,fb⟩ := hf.rat.exists_rightInverse hs
  let K := 1 - b * (1 - u.K) * f
  have fk : f * K = u.K * f := by
    unfold K
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, fb, Matrix.one_mul, Matrix.sub_mul, Matrix.one_mul,
      sub_sub_cancel]
  refine ⟨{
    u with
    v := b *ᵥ u.v
    K := K
    M := u.M * X.dR Y f
    vrat := hb.mulVec u.vrat
    krat := ?_
    mrat := u.mrat.mat_mul (isRationalPoint_bot.mp hf.rat_dR)
    onto := msurj_mul u.onto sdr
    arch := ?_
    kill := ?_
    pad := ?_
    defect := ?_
  }⟩
  · simp only [K, sub_eq_add_neg]
    exact isRationalPoint_one.add
      ((hb.mat_mul (isRationalPoint_one.add u.krat.neg)).mat_mul hf.rat).neg
  · rw [mulVec_mulVec, Matrix.mul_assoc, comm, ← Matrix.mul_assoc, mulVec_mulVec,
      Matrix.mul_assoc, fb, Matrix.mul_one, ← mulVec_mulVec, u.arch]
  · rw [Matrix.mul_assoc u.M, comm, ← Matrix.mul_assoc u.M, Matrix.mul_assoc _ f,
      fk, ← Matrix.mul_assoc, u.kill, Matrix.zero_mul]
  · intro ι
    rw [mulVec_mulVec, Matrix.mul_assoc, hf.pp_comm, ← Matrix.mul_assoc, mulVec_mulVec,
      Matrix.mul_assoc, fb, Matrix.mul_one, ← mulVec_mulVec, u.pad]
  · intro σ
    unfold K
    rw [sub_mulVec, one_mulVec, sub_eq_self, ← mulVec_mulVec, ← mulVec_mulVec,
      mulVec_sub f, mulVec_smul, mulVec_mulVec _ f, hf.rho_comm,
      ← mulVec_mulVec, mulVec_mulVec _ f, fb, one_mulVec,
      sub_mulVec, one_mulVec, u.defect, sub_self, mulVec_zero]

public theorem lift (h : X.Subquotient Y) (u : Raw e χ X) : Nonempty (Raw e χ Y) := by
  obtain ⟨_,_,_,_,hi,mi,hg,sg⟩ := h
  obtain ⟨v⟩ := epi hg sg u
  exact mono hi mi v

end Raw
end OAI.NumberTheory.Transcendence.MumfordTate.B
