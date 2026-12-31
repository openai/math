module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Voucher
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Haven
import OAI.NumberTheory.Langlands.LatticeModifications.Desk.Util

/-!
# Voucher theorem (interface)
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint
open AG

universe v
variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
  {S : Shape R} {σ : Type} [Finite σ]
  {A : Type} [Preorder A] {T : Node.Tower R.k A}

namespace City

variable (C : City.{v} S σ T) [C.Flourishes]

structure Market : Prop where
  issue : C.Gates → C.Issuing
  mix {a} {i : C.cells a} {n} {x y z α β γ} (q : ℚ)
    (hx : C.Voucher i x n α) (hy : C.Voucher i y n β) (hz : C.Voucher i z n γ)
    (he : EO.part n α = EO.part n β + q • EO.part n γ) :
    ∃ b, ∃ j : C.cells b, ∃ f : C.Move i j,
      (C.q j).desk.Blend (f.script x) (f.script y) q (f.script z)


variable {C}

lemma Market.agree (h : C.Market) {a} {i : C.cells a} {n} {x y α β}
    (hx : C.Voucher i x n α) (hy : C.Voucher i y n β)
    (he : EO.part n α = EO.part n β) :
    ∃ b, ∃ j : C.cells b, ∃ f : C.Move i j,
      (C.q j).desk.Agree (f.script x) (f.script y) := by
  obtain ⟨b,j,f,m⟩ := h.mix 0 hx hy hy (by simpa)
  refine ⟨b,j,f,?_⟩
  intro _ _ _ _ r s
  have z := m r s s
  rw [Rat.cast_zero,zero_smul,add_zero] at z
  exact z.larger (by simp)

end City

variable (R)

class MarketAPI : Prop where
  market {S : Shape R} {σ : Type} [Finite σ]
      {A : Type} [Preorder A] {T : Node.Tower R.k A}
      (C : City.{v} S σ T) [C.Wealthy] (t : T.Warm) : C.Market

alias City.market := MarketAPI.market

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint
