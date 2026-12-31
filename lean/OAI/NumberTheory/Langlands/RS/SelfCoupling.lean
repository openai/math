module

public import OAI.NumberTheory.Langlands.RS.Coupling
import OAI.NumberTheory.Langlands.LFunctionContinuation

/-! Pole existence from local-global self matching. -/

public section

open Filter
open scoped ComplexConjugate

namespace OAI.NumberTheory.Langlands.RS

open MGL

variable {F : Type} [Field F] [NumberField F]

variable {n : ℕ} {A : Family n F} {x₀ : A.Vec}
  {ψ : ∀ v : Place F, AddCharacter v.Comp} {W : Realization A}

theorem Factored.conjugate {V : MGL n (Adele F) → ℂ}
    {w : ∀ v : Place F, MGL n v.Comp → ℂ} {c : ℂ} (h : Factored V w c) :
    Factored (fun g => conj (V g)) (fun v g => conj (w v g)) (conj c) where
  continuous v := Complex.continuous_conj.comp (h.continuous v)
  normalized := h.normalized.mono (fun v h g hg => by rw [h g hg, map_one])
  eq g := by rw [h.eq, map_mul, map_finprod _ (h.eventually g)]

theorem Realization.WhFactors.lower [IntegralFactorization F] (l : W.WhFactors ψ x₀)
    {x : A.Vec} (hx : ∀ᶠ v in cofinite, x v = x₀ v)
    {Φ : ∀ v : Place F, (Fin n → v.Comp) → ℂ} (hΦ : IsPureSB Φ)
    {D : EulerData F} (hc : D.HasContinuation)
    (hm : MatchesAlmost .equal (l.coeff x) (fun v g => conj (l.coeff x v g)) Φ D)
    (hg : ∃ Z : Mer, IsIntegral .equal (unipAdelQ n F)
      (W x) (fun g => conj (W x g)) (Adele.tensor Φ) Z ∧ Z ∉ Mer.Reg 1)
    (hl : ∀ v : Place F, ∃ I : Mer, IsIntegral .equal (unipLocalQ n v.Comp)
      (l.coeff x v) (fun g => conj (l.coeff x v g)) (Φ v) I ∧ I ∈ Mer.Reg 1) :
    D.L.ord 1 < 0 := by
  have hi : EulerInput .equal (W x) (fun g => conj (W x g))
      (l.coeff x) (fun v g => conj (l.coeff x v g)) Φ l.c (conj l.c) :=
    ⟨l.factored x hx,(l.factored x hx).conjugate,
      fun v => ⟨ψ v,l.wh_coeff x v,(l.wh_coeff x v).conj⟩, hΦ⟩
  obtain ⟨Z,hZ,hp⟩ := hg
  choose I hI hr using hl
  obtain ⟨S,hS⟩ := hm.exists
  rw [hi.factor hZ hS (I := I) (fun v _ => hI v) (hc.omit S)] at hp
  refine (hc.ord_L_le_omit S 1).trans_lt ?_
  by_contra! h
  exact hp (mul_mem (mul_mem (Mer.const_mem_Reg ..) ((Mer.Reg 1).prod_mem fun v _ => hr v))
    (MerUnits.val_mem_Reg.mpr h))

end OAI.NumberTheory.Langlands.RS
