module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Axis
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Peer

/-!
# A stronger forging criterion

The criterion asks that at the chosen refinement,
all passive columns made from allowed sparks pay all fees.
Using concrete press syntax lets us re-use rowwise certificates
even at relatively fast refinement in a sample. A transfer based
on testing each fee on one ordinary peer suffices.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge

open Supply

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
  (p : Forge M) (s : Station I) {b : Lamps M}
  (d : Duplex b D) (h : Heading D ι) (θ : ℚ →+ Entry I D)

/-- Test only on passive axes made by pressing allowed chips. -/
def Candle (E : I → Tokens) (k : I → ℕ) : Prop :=
  ∀ t, 0 < t → ∀ {Y : Fin (p.n+1) → I → Tokens} {P : Battery M}
    (f : ∀ j, StepOp (Y j) P),
    Schedule.SetUp s (θ t) Y P →
    p.Presses s E k t f →
    Quiet s Y ∧ RunsFee s s.Open d h (θ t).width (θ t).yaw (fun j => Op.ofStep (f j))

def Candles := ∀ E, Reserve s E → Slow s.U (p.Candle s d h θ E)

variable {p s h θ} {o : Office M D} {E : I → Tokens} {k : I → ℕ}

/-- License slices directly at a given refinement. -/
lemma Candle.endorsed (w : p.Candle s o.duo h θ E k) :
    ∀ t, 0 < t → ∀ q, p.Slice s E k θ t q →
      o.endorsed s s.Open h (θ t) q := by
  rintro t ht q ⟨Y,hr,hs,h⟩
  obtain ⟨f,en,press,-⟩ := h (fun i => p.net.select i (o.mask i))
  refine ⟨Y,hr,hs.usage.toAllowed,⟨hs.usage.spare.roleSpare,hs.usage.regular⟩,_,
    ?_,(w t ht f hs press).2⟩
  filter_upwards [en] with i hi
  intro a b e
  obtain ⟨r,hr⟩ := hi a b e
  exact ⟨r,hr _ rfl⟩

lemma Candles.endorsed (w : p.Candles s o.duo h θ) :
    p.Honors s θ (fun t => o.endorsed s s.Open h (θ t)) := by
  intro E hE
  obtain ⟨m,hm,w⟩ := w E hE
  exact ⟨m,hm,fun k k₁ k₂ => (w k k₁ k₂).endorsed⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge
