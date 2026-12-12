module

public import OAI.NumberTheory.Transcendence.MumfordTate.B.PacketLift
import OAI.NumberTheory.Transcendence.MumfordTate.B.PacketFrame
import OAI.NumberTheory.Transcendence.Groups.RationalPoint

/-!
# Sharpening a raw test

Use denominator freedom twice: make the frame integral on the inverse side,
and leave room to lift Galois transport defects in fixed integral kernel
directions, despite not knowing a saturated coordinate system explicitly.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.MumfordTate.B
open Matrix Groups Arith.Local

variable {p : Nat.Primes} {T U : Type} [Fintype T] [DecidableEq T] [Fintype U] [DecidableEq U]

lemma carry (s : Test p T U) (d : ℂ) (v : T → ℂ) (K : Matrix T T ℂ)
    (hk : s.ker ℂ = d • K) (hv : s.vec ℂ = d^2 • v)
    (v₀ : T → ℤ_[p]) (hv₀ : stdEmbInt p ∘ v₀ = d • v)
    (R : Matrix T T ℂ) (ρ : Matrix T T ℤ_[p]) (χ : ℂ) (c : ℤ_[p])
    (hρ : ρ.map (stdEmbInt p) = R) (hc : stdEmbInt p c = χ)
    (h : K *ᵥ (R *ᵥ v - χ ^ s.r • v) = R *ᵥ v - χ ^ s.r • v) :
    s.Carries ρ c := by
  refine ⟨ρ *ᵥ v₀ - c ^ s.r • v₀, (stdEmbInt_injective p).comp_left ?_⟩
  beta_reduce
  rw [cast_mulVec, cast_vadd, cast_mulVec, cast_vsmul, cast_vsub, cast_mulVec,
    cast_vsmul, s.map_vec, s.map_ker, map_pow, hc, hρ, hv, hv₀, hk]
  rw [mulVec_smul, mulVec_smul, smul_comm (χ ^ s.r), smul_comm (χ ^ s.r),
    ← smul_sub, smul_mulVec, mulVec_smul, smul_smul d d, ← sq, h, ← smul_add, add_sub_cancel]

public theorem Raw.sharpen {e : Scope p} {χ : GK ⊥ → ℂ} {X : Sys ⊥ T}
    (u : Raw e χ X) :
    ∃ (n : ℕ) (s : Test p T (Fin n)),
      s.Arch X.P.val ∧
      (∀ ι, s.Reads (X.pp p ι).val (e.j ι) (e.t ι)) ∧
      ∀ (σ : GK ⊥) (ρ : Matrix T T ℤ_[p]) (c : ℤ_[p]),
        ρ.map (stdEmbInt p) = (X.rho p σ).val →
        stdEmbInt p c = χ σ →
        s.Carries ρ c := by
  obtain ⟨M, hm⟩ := isRationalPoint_matrix_iff_range.mp u.mrat
  obtain ⟨K, hk⟩ := isRationalPoint_matrix_iff_range.mp u.krat
  have : ∀ i, ∃ x, algebraMap ℚ ℂ x = u.v i :=
    fun i => isRationalPoint_iff.mp (fun σ h => congrFun (u.vrat σ h) i)
  choose v hv using this
  obtain ⟨n,S,d,v',k,hd,hM,hv',hk'⟩ := exists_frame M (hm.symm ▸ u.onto) v K
  rw [hm] at hM
  rw [hk] at hk'
  rw [show algebraMap ℚ ℂ ∘ v = _ from funext hv] at hv'
  let s : Test p T (Fin n) :=
    ⟨S,u.r,u.pos,u.even,d • v',k,u.A,u.ne,u.α,u.c,u.apart⟩
  change s.rows ℂ = _ at hM
  change s.ker ℂ = _ at hk'
  have hv'' : s.vec ℂ = (d:ℂ)^2 • u.v :=
    (cast_vsmul ..).trans (by rw [hv', smul_smul, sq]; rfl)
  have apply (P : Matrix T T ℂ) :
      s.rows ℂ *ᵥ (P *ᵥ s.vec ℂ) = u.M *ᵥ (P *ᵥ u.v) := by
    rw [hM, hv'', smul_mulVec, mulVec_smul, mulVec_smul,
      inv_smul_smul₀ (pow_ne_zero _ (by exact_mod_cast hd))]
  refine ⟨n,s,⟨(apply _).trans u.arch,?_⟩, fun ι => (apply _).trans (u.pad ι),
    fun σ ρ c hρ hc => carry s d u.v u.K hk' hv'' (fun i => (v' i : ℤ_[p])) ?_
      _ _ _ _ hρ hc (u.defect σ)⟩
  · rw [hM,hk',smul_mul,smul_mul,Matrix.mul_smul,u.kill,smul_zero,smul_zero]
  · exact Eq.trans (funext fun i => map_intCast _ (v' i)) hv'

end OAI.NumberTheory.Transcendence.MumfordTate.B
