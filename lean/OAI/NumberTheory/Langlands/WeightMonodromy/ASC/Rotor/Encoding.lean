module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.RotorKeys
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Safe

/-!
# Encoding condition

The hot knob as an additive map on words is a linear function of the
representation matrix at the inverse label. Thus both high and low
markers are driven by additive families.
-/

@[expose] public section

open OAI.ArithmeticGeometry.Langlands

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
  (ρ : ZpMatRep ℓ (AbsGal ℚ) ι) (n : ℕ) (K : GField)
  {I : Type} (r : Recipe K.G I)

structure Encoding : Prop extends Live r ℓ n where
  carries {σ τ} : K.proj σ = K.proj τ → ρ.red n σ = ρ.red n τ
  linear : ∃ L : Matrix ι ι (ZMod (ℓ^n)) →+ (hub r →+ hub r),
    ∀ σ : AbsGal ℚ, root r (K.proj σ)⁻¹ = L (ρ.red n σ)

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Encoding

open GaloisReciprocity.Winding

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
  {ρ : ZpMatRep ℓ (AbsGal ℚ) ι} {n : ℕ} {K : GField} {I : Type} {r : Recipe K.G I}
  (h : Encoding ρ n K r)
include h

theorem low : IsReading ρ n K Set.univ ((hub r).prod (hub r)) (hub r)
    (fun g => graph _ _ (root r g)) := by
  obtain ⟨L, hL⟩ := h.linear
  refine ⟨{ toFun := fun m => (L m).comp (AddMonoidHom.fst _ _)
            map_zero' := by simp
            map_add' := fun _ _ => by rw [map_add]; rfl },
    AddMonoidHom.snd _ _, ?_⟩
  rintro σ - ⟨x,y⟩ ⟨x',y'⟩
  have e := hL σ⁻¹
  rw [map_inv, inv_inv] at e
  dsimp only
  rw [e]
  exact Iff.rfl

theorem high {c T L : ℝ} {p : Nat.Primes} (hp : p.val = ℓ)
    (i : I) (hT : 0 < T) (hL : 0 < L)
    (bound : c * L * logPrime p / Real.sqrt (Real.log (Nat.card (tip r i))) ≤ T) :
    Safe ρ c p K n T L (hub r) (tip r i) (fun g => far r i g⁻¹) where
  m_pos := h.n_pos
  T_pos := hT
  L_pos := hL
  killD := h.kill
  killE := h.kill_tip i
  nontrivial := h.card_tip i
  bound := by rwa [budget, ite_eq_left hp]
  carries _ := h.carries
  coeff _ := by
    obtain ⟨L', hL'⟩ := h.linear
    refine ⟨{ toFun := fun m => (r.mix i).comp (L' m)
              map_zero' := by simp
              map_add' := fun x y => by apply AddMonoidHom.ext; simp }, fun σ => ?_⟩
    rw [far, hL']
    rfl

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Encoding
