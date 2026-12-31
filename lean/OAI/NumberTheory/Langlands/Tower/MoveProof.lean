module

public import OAI.NumberTheory.Langlands.Tower.Move
import OAI.NumberTheory.Langlands.Tower.Cover.TiltApprox
import OAI.NumberTheory.Langlands.Param.ApproxProof
import OAI.NumberTheory.Langlands.Param.EmbeddingProof
import OAI.NumberTheory.Langlands.Tower.FreeProof

/-!
# Parameter motion over the tower
-/

namespace OAI.NumberTheory.Langlands.Tower

variable {p : ℕ} [Fact p.Prime] {S : Set (Cp p)} {T : Tower (Cp p) S}

local notation "F" => Tilt p (Cp p)

open IntermediateField Polynomial in
lemma constants : ∃ k : Subfield F, (∀ a ∈ k, a ≠ 0 → ‖a‖ = 1) ∧
    ∀ a : F, ∀ n : ℕ, 1 < n → a ^ n = a → a ∈ k := by
  let := ZMod.algebra F p
  refine ⟨(algebraicClosure (ZMod p) F).toSubfield, ?_, ?_⟩
  · intro a ha ha'
    let L := (ZMod p)⟮a⟯
    let b : L := ⟨a, mem_adjoin_simple_self (ZMod p) a⟩
    have : FiniteDimensional (ZMod p) L :=
      adjoin.finiteDimensional (mem_algebraicClosure_iff'.mp ha)
    have : Finite L := Module.finite_of_finite (ZMod p)
    let := Fintype.ofFinite L
    have hb : b ≠ 0 := fun h => ha' (congrArg Subtype.val h)
    have h : a ^ (Fintype.card L - 1) = 1 :=
      congrArg Subtype.val (FiniteField.pow_card_sub_one_eq_one b hb)
    have hn : 0 < Fintype.card L - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hn.ne').mp
    rw [← norm_pow, h, norm_one, one_pow]
  · intro a n hn ha
    apply mem_algebraicClosure_iff'.mpr
    refine ⟨Polynomial.X ^ n + -Polynomial.X, monic_X_pow_add (by simpa using hn), ?_⟩
    simp [ha]

theorem Cover.moves (L : T.Cover) : T.Moves := by
  intro t ht ht' h z hz hz' c hc hzv
  have hu : Param.Uniform T.tiltAlgebra := ⟨TiltFn.bdd, TiltFn.closed⟩
  have hr : Param.HasRoots T.tiltAlgebra := by
    refine Param.approxTheorem p ⟨t, ht, ht'⟩ hu ?_ L.approx
    intro f hf
    exact ⟨_, TiltFn.frob hf (-1), fun x => by
      rw [zpow_neg_one]; exact (AG.pfrobEquiv F p).apply_symm_apply _⟩
  obtain ⟨k, hk, hk'⟩ := constants (p := p)
  obtain ⟨y, hy, hyv, hyc, hyt⟩ := Param.embeddingTheorem hu hr k hk ht ht' h hz hz' hc hzv
  exact ⟨y, hy, hyv, fun x a n hn ha => hyc x a (hk' a n hn ha), hyt⟩

public theorem moveAPI : MoveAPI := by
  constructor
  intro p _ S hc r R hr h
  obtain ⟨T, ⟨L⟩⟩ := freeTheorem hc hr h
  exact ⟨T, L.hasCoord, L.moves⟩

end OAI.NumberTheory.Langlands.Tower
