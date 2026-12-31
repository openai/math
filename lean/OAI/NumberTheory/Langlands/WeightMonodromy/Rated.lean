module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ResSlot
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal.SensorBasic

/-!
# Local normalization
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open IsLocalRing Tensor

variable {K : Type} [NormedField K]

namespace Thread.Thermal

/-- Local prices follow the norm with coefficient reciprocal depth. -/
structure Rated (T : Thermal K) : Prop where
  abs (i w) (x : K) : (T.τ i w).abs x = ‖x‖
  scale (i w) : (T.τ i w).scale = i.b⁻¹

end Thread.Thermal

variable [IsUltrametricDist K] [Bose.FreshAPI]
  {L ι : Type} [Nonempty L]

section

variable {p : Price Bose.Space K} {τ : Tariff K}
  (hp : p.MetricLaw τ) (hτ : τ.side = 0) (ha : ∀ x, τ.abs x = ‖x‖)

include hp hτ ha

lemma fresh_of_residue {y : ι → L → K} (h : ∀ i x, ‖y i x‖ ≤ 1)
    {k C : Type} [Field k] [Finite k]
    (j : k →+* resField K) (e : L ≃ C × (ι → k))
    (hr : ∀ i x, residue (integers K) ⟨y i x, h i x⟩ = j ((e x).2 i)) :
    Bose.Fresh p τ (Nat.card k) y := by
  apply Bose.FreshAPI.residue hp hτ (SubringClass.subtype (integers K))
    (residue (integers K)) j ?_ ?_ e
  · exact fun i x => ⟨⟨_, h i x⟩, rfl, hr i x⟩
  · intro a
    rw [ha]
    exact a.property
  · intro a
    rw [ha]
    exact (residue_eq_zero_iff (a : integers K)).trans integers.mem_maximalIdeal

lemma ResSlot.fresh [Finite L] {y : L → K} {q : ℕ} (h : ResSlot q y) :
    Bose.Fresh p τ q (fun _ : Unit => y) := by
  obtain ⟨k, _, rfl, C, e, hr⟩ := h.exists_equiv
  apply fresh_of_residue hp hτ ha (fun _ => h.norm_le) k.subtype
    (e.trans (Equiv.prodCongr (Equiv.refl _) (Equiv.funUnique ..).symm))
  exact fun _ x => hr x

end

namespace Thread.Thermal
variable {T : Thermal K}

lemma Rated.fresh (r : T.Rated)
    {y : ι → L → K} (h : ∀ i x, ‖y i x‖ ≤ 1)
    {k C : Type} [Field k] [Finite k]
    (j : k →+* resField K) (e : L ≃ C × (ι → k))
    (hr : ∀ i x, residue (integers K) ⟨y i x, h i x⟩ = j ((e x).2 i)) :
    T.Fresh (Nat.card k) (fun _ => y) :=
  fun i w => fresh_of_residue (T.law i w) (T.side i w) (r.abs i w) h j e hr

lemma Rated.slot (r : T.Rated) [Finite L] {y : L → K} {q : ℕ} (h : ResSlot q y) :
    T.Slot q (fun _ => y) :=
  fun i w => h.fresh (T.law i w) (T.side i w) (r.abs i w)

end Thread.Thermal
end OAI.NumberTheory.Langlands.WeightMonodromy
