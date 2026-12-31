module

public import OAI.NumberTheory.Langlands.LatticeModifications.Flight.Farm.Register
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Modulus

/-!
# Bounded light

Sanity check on the whole values and slow values where we need to
pass between year's cuts and ultraproduct cuts.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Flight.Farm

open PIT Supply Filter
open scoped Ac Topology

variable {I : Type} {M : Machine I}
variable {b : Farm M}

public abbrev Safe (b : Farm M) (w : Batch M.N) := b.plan.ok (glow b.p w)

public lemma Fair.height (h : b.Fair) :
    Tendsto (fun i => b.rate i * (M.bench i).rank (b.ballast i)) b.U.f (𝓝 b.h) := by
  have h' := h.tends.mul h.frozenNorm
  rw [mul_one] at h'
  apply h'.congr'
  filter_upwards with i
  rw [ballast,(M.bench i).rank_tensor,mul_left_comm,rate]

lemma footprint (h : b.Fair) {w : Batch M.N} {m : I → Marker}
    {R} {W : I → Tokens}
    (word : ∀ᶠ i in b.U.f, TestWord b.F (b.st.K i) R (W i) (m i))
    {price : I → ℝ} (paid : ∀ i, 0 ≤ price i)
    {a} (due : Tendsto (fun i => (b.st.s i).unit (m i) * price i) b.U.f (𝓝 a))
    (cost : ∀ᶠ i in b.U.f, len _ (glow b.p w i) =
      (b.p i).eye.scale * ((M.bench i).rank (M.V i (W i)) * price i)) :
    b.Safe w := by
  obtain ⟨σ,_,t⟩ := h.scale
  obtain ⟨v,p⟩ := h.aboard.positive
  obtain ⟨d,_,f⟩ := p.rank_bound R
  refine ⟨σ * (d * a) + 1, ?_⟩
  filter_upwards [f,word,cost,(t.mul (due.const_mul d)).eventually
    (ge_mem_nhds (lt_add_one _))] with i hi hw hc bd
  rw [hc]
  apply le_trans _ bd
  apply mul_le_mul_of_nonneg_left _ (b.p i).eye.scale_pos.le
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hi _ _ hw) (paid i)

namespace Saddle.Ripe

variable {n : ℕ} {s : Saddle b n}

public lemma last (h : s.Ripe) : b.Safe (b.whole s.g) := by
  obtain ⟨R,δ,_,space⟩ := spacious h.fair
  exact footprint h.fair ((space s h).mono fun _ c => c.some.z)
    (fun i => (M.bench i).rank_nonneg _) h.fair.height
    (h.placed.mono fun _ p => p.last_cost)

public lemma first (h : s.Ripe) (j) : b.Safe (b.whole (s.a j)) := by
  obtain ⟨R,δ,_,space⟩ := spacious h.fair
  exact footprint h.fair ((space s h).mono fun _ c => c.some.y j)
    (fun i => (M.bench i).rank_nonneg _) h.fair.height
    (h.placed.mono fun _ p => p.first_cost j)

public lemma mid (h : s.Ripe) (j) : b.Safe (s.slow j).box := by
  obtain ⟨R,δ,_,space⟩ := spacious h.fair
  apply footprint h.fair ((space s h).mono fun _ c => c.some.w j)
    (fun i => one_div_nonneg.mpr (s.unit_pos i j).le) (a := 1) _ (.of_forall fun _ => Placed.mid_cost j)
  exact tendsto_const_nhds.congr fun i => (mul_div_cancel₀ _ (s.unit_pos i j).ne').symm

end Saddle.Ripe
end OAI.NumberTheory.Langlands.LatticeModifications.Flight.Farm
