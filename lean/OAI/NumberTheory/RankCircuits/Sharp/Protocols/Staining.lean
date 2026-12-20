module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Flying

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

variable [Fintype N] [Nonempty N] [Laws P] [IsGalois ℚ K] [Spectrum.WAPI]
variable {ι : K →+* F} {b : Band} {m : ℕ}

/-- Apply one further tag to a payload, using an input tag-mask. -/
theorem stain (p : Batch.On P K N) {x : Batch.On P K N}
    (h : Mark ι b m x.desk x.signal) :
    ∃ y : Batch.On P K N,
      Mark ι b m y.desk y.signal ∧
      p.desk.Carries p.signal y.desk y.signal ∧
      (∀ c, ∃ a, y.signal c = p.signal a) ∧
      y.desk.e = x.desk.e + p.desk.e - combine x.desk x.signal p.desk p.signal ∧
      y.desk.ht ≤ x.desk.ht + p.desk.ht := by
  let z := x.desk.pair p.desk
  let u := join x.signal p.signal
  let r := z.reveal u
  have left := (Holds.fst x.desk p.desk).comp r.holds
  have right := (Holds.snd x.desk p.desk).comp r.holds
  let v : x.α × p.α → N → 𝓞 K := p.signal ∘ Prod.snd
  have det : r.k.H v = r.k.e := by
    apply H_determine _ _ r.kernel.vanish
    rintro ⟨a,b⟩ ⟨c,d⟩ h h'
    have e : b = d := p.inj h
    subst d
    exact Prod.ext (x.inj (add_right_cancel h')) rfl

  have tag : Mark ι b m r.k v := by
    have eq : v = u - x.signal ∘ Prod.fst := by
      funext ⟨a,b⟩
      simp [v,u,join]
    rw [eq]
    exact (Mark.blank r.kernel.vanish).sub (h.holds left)
  obtain ⟨y,o,c,q⟩ := r.k.image_batch v
  refine ⟨y,o.tagged tag,(right.signal p.signal).trans c,?_,?_,?_⟩
  · intro a; obtain ⟨b,h⟩ := q a
    exact ⟨_,h⟩
  · rw [←lanes_e,o.e,mul_div_cancel₀ _ (lane_pos N).ne',det,r.kernel.e,
      ←Desk.e_pair]
    rfl
  · apply le_trans _ (x.desk.ht_pair p.desk)
    have bound : y.desk.ht ≤ r.k.ht := by
      rw [←lanes_h]
      exact (le_div_iff₀' (lane_pos N)).mp o.h
    exact bound.trans ((le_add_of_nonneg_right r.kernel.nonneg).trans r.kernel.ht')

end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
