module
public import OAI.NumberTheory.RankCircuits.XL.Reef.Ledge
public import Mathlib.RingTheory.Nakayama

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open Gal North
open scoped Matrix

namespace Tack

variable {p q : Nat.Primes} {W : GRep p}

/-- Absolute irreducibility gives full matrix span integrally. -/
lemma span_rho (hi : W.Irred) : Submodule.span ℤ_[p] (Set.range W.rho) = ⊤ := by
  let S := Submodule.span ℤ_[p] (Set.range W.rho)
  let pr : Mat ℤ_[p] →+* Mat (ZMod p) := PadicInt.toZMod.mapMatrix
  have cover (B : Mat (ZMod p)) : ∃ A ∈ S, pr A = B := by
    have h : B ∈ Submodule.span (ZMod p) (Set.range W.bar.rho) := hi.ge Submodule.mem_top
    induction h using Submodule.span_induction with
    | mem B h =>
      obtain ⟨g,rfl⟩ := h
      exact ⟨W.rho g, Submodule.subset_span ⟨g,rfl⟩,rfl⟩
    | zero => exact ⟨0,S.zero_mem,map_zero _⟩
    | add B C _ _ h h' =>
      obtain ⟨_,h,rfl⟩ := h
      obtain ⟨_,h',rfl⟩ := h'
      exact ⟨_,S.add_mem h h', map_add ..⟩
    | smul a B _ h =>
      obtain ⟨A,h,rfl⟩ := h
      refine ⟨a.val • A,S.toAddSubmonoid.nsmul_mem h _, ?_⟩
      rw [map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
  refine top_unique (Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
    (IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top).ge (fun A _ => ?_))
  obtain ⟨B,hB,he⟩ := cover (pr A)
  have hz : pr (A-B) = 0 := by rw [map_sub,he,sub_self]
  choose C hC using fun i => (flush_eq_zero ((A-B) i)).mp
    (funext fun j => congrArg (fun M => M i j) hz)
  have hd : A - B = (p.val : ℤ_[p]) • Matrix.of C := by
    rw [Nat.cast_smul_eq_nsmul]
    exact Matrix.ext fun i j => congrFun (hC i) j
  refine Submodule.mem_sup.mpr ⟨B,hB,A-B,?_,add_sub_cancel _ _⟩
  rw [hd]
  refine Submodule.smul_mem_smul ?_ Submodule.mem_top
  rw [PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton]

variable {M : Type} [AddCommGroup M]

lemma far {f : ℕ → M} (hf : ∀ k, f k = p.val • f (k+1)) (k j : ℕ) :
    f k = (p.val^j : ℕ) • f (k+j) := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ,mul_smul,← Nat.add_assoc, ← hf, ← ih]

variable [Module ℤ_[p] M]

/-- A compatible family cannot be annihilated by one nonzero p-adic. -/
lemma stretch {f : ℕ → M} (hf : ∀ k, f k = p.val • f (k+1))
    {a : ℤ_[p]} (ha : a ≠ 0) (hz : ∀ k, a • f k = 0) (k : ℕ) :
    f k = 0 := by
  have h (n) := hz n
  rw [PadicInt.unitCoeff_spec ha] at h
  specialize h (k + a.valuation)
  rw [mul_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul,← far hf] at h
  have h' := congrArg ((↑((PadicInt.unitCoeff ha)⁻¹) : ℤ_[p]) • ·) h
  rwa [← mul_smul,Units.inv_mul,one_smul,smul_zero] at h'

/--
Suppose δ is a compatible family of linear maps killing commutators between
ρ and F. Then δ vanishes (for absolutely irreducible ρ and nonscalar F).
-/
lemma comm_test (hi : W.Irred) (F : Mat ℤ_[p]) (hn : F.trace ^ 2 ≠ 4 * F.det)
    (δ : ℕ → Lane p →ₗ[ℤ_[p]] M) (hd : ∀ k v, δ k v = p.val • δ (k+1) v)
    (hc : ∀ g k v, δ k (W.rho g *ᵥ (F *ᵥ v)) = δ k (F *ᵥ (W.rho g *ᵥ v)))
    (b : ℕ) (w : Lane p) : δ b w = 0 := by
  have he (A : Mat ℤ_[p]) (k v) : δ k (A *ᵥ (F *ᵥ v)) = δ k (F *ᵥ (A *ᵥ v)) := by
    have hm := (span_rho hi).ge (Submodule.mem_top (x := A))
    induction hm using Submodule.span_induction with
    | mem A h => obtain ⟨g,rfl⟩ := h; exact hc g k v
    | zero => simp
    | add X Y _ _ h h' => rw [Matrix.add_mulVec,map_add,h,h',Matrix.add_mulVec,Matrix.mulVec_add,map_add]
    | smul a X _ h => rw [Matrix.smul_mulVec,map_smul,h, Matrix.smul_mulVec,Matrix.mulVec_smul,map_smul]
  by_contra hw
  have hs (a : ℤ_[p]) (ha : ∀ k, a • δ k w = 0) : a = 0 := by
    by_contra hne
    exact hw (stretch (fun k => hd k w) hne ha b)
  have hp (i j : Fin 2) (k) : F i j • δ k w = (if i = j then δ k (F *ᵥ w) else 0) := by
    let A : Mat ℤ_[p] := Matrix.of fun s t => if i = t then w s else 0
    have hA (v) : A *ᵥ v = v i • w := by
      funext s
      simp [A,Matrix.mulVec,dotProduct,mul_comm]
    have ha := he A k (Pi.single j 1)
    rw [Matrix.mulVec_single_one,hA,map_smul,hA,Pi.single_apply] at ha
    refine ha.trans ?_
    split <;> simp
  have hd' : F 0 0 = F 1 1 := sub_eq_zero.mp (hs _ (fun k => by rw [sub_smul,hp,hp]; simp))
  have hz : F 0 1 = 0 := hs _ (fun k => by rw [hp]; simp)
  apply hn
  rw [Matrix.trace_fin_two,Matrix.det_fin_two,hz,hd']
  ring
