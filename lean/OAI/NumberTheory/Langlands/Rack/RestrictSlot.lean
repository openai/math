module

public import OAI.NumberTheory.Langlands.Rack.Signed
public import OAI.NumberTheory.Langlands.LMS.RestrictSlot.RestrictSlot

/-!
# Negative families and restriction

Negative families pull back. No bounded-window or tail hypothesis:
the trick is to express the pullback by a meet with an arbitrarily high
cap on the smaller row. After any passive tensor factor, this allows
detecting order against arbitrary points via shear, by letting the cap
go to infinity.
-/

public section

namespace OAI.NumberTheory.Langlands.Rack

open LMS

variable {C : Ac} [Tensor C] [Rows C] {S : LMS C} {A B : Row C}
  {Ω : Type*} {J : JensenTest Ω} {g : Gens S Ω}

private lemma bound {X Y : Type*} [MetricSpace X] [MetricSpace Y] {f : Ω → X} {g : X → Y}
    {c} (h : LipschitzWith c g) (hf : HasBound f) : HasBound (fun t => g (f t)) :=
  HasBound.of_mem (h.isBounded_image hf.isBounded_range) fun t => ⟨_, ⟨t, rfl⟩, rfl⟩

lemma Signed.restrictSlot {s : A.Same B} {σ : s.sum.Iso s.sum} {r : S B → S A}
    {y : Ω → S B} (hy : Signed J S g .neg y)
    (hr : ∀ y, RestrictSlot s σ y (r y)) :
    Signed J S g .neg (fun t => r (y t)) := by
  intro m hm hj T hT
  obtain ⟨by', hperf⟩ := hy hm hj T hT
  have br := bound (RestrictSlot.lipschitz hr) by'
  refine ⟨br, ?_⟩
  intro D w hw
  have bm := bound (S.lipschitz_mul _ _) (br.prodMk hw.1)
  refine ⟨bm, ?_⟩
  intro a ha
  obtain rfl := Set.mem_singleton_iff.mp ha
  obtain ⟨bw, h⟩ := hperf hw
  refine (hr (y J.center)).le_mul (w J.center) ?_ (h .neg rfl)
  rw [← T.sum (s.mul .rfl) bm bw,
      ← T.act _ (bound (S.lipschitz_sum _) (bm.prodMk bw))]
  exact congrArg _ (funext fun t => (hr (y t)).fix_mul (w t))

end OAI.NumberTheory.Langlands.Rack
