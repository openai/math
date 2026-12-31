module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.SamplingResonance

/-! # Listening to a patrol -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AG Space Wall Filter _root_.Topology Brackish

variable {R : Roster} {S : Shape R} {O : Layer S} [NeZero O.level]
    {T : Trait S} {F : FieldOver R.toGround} {D : Setting R}
    {M : Model O T} {r : Reading D O} (N : Precision S)
    {d : ℕ} {s : M.deck.special.gd.Pixel} {H : Hasse s d}
    (Z : Set (M.deck.space F.ring)) {C : Scene S F}

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
    [Good (pt R.k)] [ChartChow R.k] (k : Ledger H r)

variable {N Z k} {ct : M.deck.Activation r C} {ξ ε c D₀ j : ℝ}

open ENNReal (ofReal)

theorem heard_list {Z' : Set (M.deck.space F.ring)}
    (h : k.HasList Z' ct ξ ε c D₀ j)
    (hj : 0 < j) (he : 0 < ε)
    (ok : ∀ {a b u}, Passes ct s Z H.line a b u → Potential ct s Z' H.line a b u) :
    ∃ L, HeardList Z k ct ξ ε c D₀ j L := by
  obtain ⟨L,h⟩ := h
  have zero := h 0 fun _ => le_rfl
  refine ⟨L,?_,fun wt hw => (h wt hw).count,zero.safety,fun a b u F hh =>
    zero.success a b u F (fun i => ok (hh i))⟩
  intro ω
  let w (n : ℕ) p := (min (ticketWeight ω p) n).toReal
  have we n p : ofReal (w n p) = min (ticketWeight ω p) n :=
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top (by simp) (min_le_right ..))
  have lim p : Tendsto (fun n => ofReal (w n p)) atTop (𝓝 (ticketWeight ω p)) := by
    simpa [we] using (tendsto_const_nhds (x := ticketWeight ω p)).min ENNReal.tendsto_nat_nhds_top
  refine le_of_tendsto'
    (ENNReal.Tendsto.const_mul
      (tendsto_finsetSum _ fun i _ =>
        ENNReal.Tendsto.const_mul (lim (L.plaque i)) (.inr (by simp)))
      (.inr (by finiteness))) fun n => ?_
  have wn p : 0 ≤ w n p := ENNReal.toReal_nonneg
  have b : j ^ d * L.total (w n) ≤ (1 + ε) * k.integral (w n) := (h _ wn).count
  refine le_trans ?_ ((ENNReal.ofReal_le_ofReal b).trans ?_)
  · rw [Patrol.total, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hj.le,
      ENNReal.ofReal_sum_of_nonneg fun _ _ => mul_nonneg (by positivity) (wn _)]
    simp [ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  · rw [Ledger.integral, ENNReal.ofReal_mul (by positivity), Ledger.total,
      ENNReal.ofReal_mul (pow_nonneg k.proper.pos.le d), ENNReal.ofReal_pow k.proper.pos.le,
      ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (wn _) (by exact_mod_cast k.nonneg i)]
    refine mul_le_mul_right ?_ _
    refine mul_le_mul_right (Finset.sum_le_sum fun i _ => ?_) _
    rw [ENNReal.ofReal_mul (wn _), we]
    gcongr
    exact min_le_left ..

public theorem resonate {Z' : Set (M.deck.space F.ring)}
    (audit : Audit k) (shoal : Shoal M s d) (still : StillCenter s) (pat : Patency r H)
    (wave : ∀ ω : Brine D, ∃ ν, Salt.Waves S ω ν) (h : HarvestSampling N Z' k)
    (ok : ∀ {C : Scene S F} {ct : M.deck.Activation r C}, Tuned ct N →
      ∀ {a b u}, Passes ct s Z H.line a b u → Potential ct s Z' H.line a b u) :
    Resonance N Z k := by
  refine ⟨audit,shoal,wave,?_,fun w t => (w.ledger t k).2.2,?_,?_⟩
  · intro ω
    obtain ⟨ν,w⟩ := wave ω
    refine ⟨w.detect (shoal.coast r) shoal.selects still pat k, fun mild => ?_⟩
    obtain ⟨t⟩ := (w.scoops (shoal.coast r)).mp mild
    exact (w.ledger t k).1
  · intro C ct tune ξ x ε e
    obtain ⟨c,d,p,q,list⟩ := h.fixed ct tune ξ x ε e
    refine ⟨c,d,p,q,?_⟩
    filter_upwards [list, self_mem_nhdsWithin] with j l jpos
    exact heard_list l jpos e (ok tune)
  · intro t ht C₀ ξ x ε e
    obtain ⟨c,d,B,p,q,list⟩ := h.scale t ht C₀ ξ x ε e
    refine ⟨c,d,B,p,q,?_⟩
    filter_upwards [list, self_mem_nhdsWithin] with j l jpos
    intro C ct tune near wave
    exact heard_list (l C ct tune near wave) jpos e (ok tune)

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
