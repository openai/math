module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Dye
public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Overlap

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open DeskTheory
open scoped NumberField

variable {F : Type} [Field F] [NumberField F] {S : Scene} {P : Setup F S}

open Real Module
open Flow (Test)

namespace Sharp.Protocols

variable {α β γ A B : Type}

variable {K : Type} [Field K] [NumberField K] {N : Type}

/-- Single-color branch at all orders and finite precisions. -/
def Payload (P : Setup F S) (ι : K →+* F) (C : ℝ) :=
  ∀ (b : Band), b.b ≤ 2*b.a → ∀ m : ℕ, 0 < m →
  ∀ w, HR.rad K ≤ exp w → ∀ B, Finset.Nonempty B → Small w B →
  ∀ g, 1 ≤ g →
    ∃ x : Batch P K, x.Tagged ι b m ∧ Uses B x ∧
      log B.card - m*b.ell - dimℚ K * m * exp (-g) ≤ x.e ∧
      x.h ≤ m*b.mu * load K C b.ell m w g

theorem Cut.payload [Spectrum.WAPI] [IsGalois ℚ K] [Laws P]
    {ι : K →+* F} {C D : ℝ} (cut : Cut P ι D) (d : 1 ≤ D)
    (c : paint D + 1 ≤ C) :
    Payload P ι C := by
  intro b ratio m pos w wide B ne small g hg
  have r := ell_one b ratio
  obtain ⟨s,t,i,j,o,e,money⟩ := split_band b ratio
    (by positivity : 0 < exp (-g) / 2) (load K (paint D) b.ell m w g)
  obtain ⟨x,p⟩ := cut.mask d s i.short _ b.ell_pos r i.length pos wide hg
  obtain ⟨y,q⟩ := cut.mask d t j.short _ b.ell_pos r j.length pos wide hg
  let N := x.I × y.I
  obtain ⟨v,uses,ve,vh⟩ := full P N B ne
  obtain ⟨u,uu,tag,_,e₁,h₁⟩ :=
    (p.copy (x.copy_spread (Equiv.refl N))).dye (v := v) pos wide hg small uses
  obtain ⟨z,last,tag₂,carry,e₂,h₂⟩ :=
    (q.copy (y.copy_spread (Equiv.prodComm x.I y.I))).dye (v := u) pos wide hg small uu
  refine ⟨z.batch,o.batch (fun l => (tag l).carry (carry.comp (fun f => f l))) tag₂,last,?_,?_⟩
  · have start : log B.card = v.batch.e :=
      mul_left_cancel₀ (lane_pos N).ne' (by rw [lanes_e,ve])
    have slack : exp (-g)/2 ≤ dimℚ K * exp (-g)/2 := by lcash only
    cash only [e,slack,start,e₁,e₂]
  · have vh₀ : v.batch.h = 0 :=
      mul_left_cancel₀ (lane_pos N).ne' (by rw [lanes_h,vh,mul_zero])
    have f : load K (paint D) b.ell m w g + 1 ≤ load K C b.ell m w g :=
      le_trans (add_le_add le_rfl (by cash only [c]))
        (load_slack (by cash only [c]) b.ell_pos r hg)
    cash only [vh₀,h₁,h₂,money,mul_le_mul_of_nonneg_left f
      (show 0 ≤ m*b.mu by lcash only)]

end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
