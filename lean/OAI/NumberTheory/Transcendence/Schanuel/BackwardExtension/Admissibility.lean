module

public import OAI.NumberTheory.Transcendence.Schanuel.Growth.TailBounds
public import OAI.NumberTheory.Transcendence.Schanuel.Growth.NormalRegister
public import OAI.NumberTheory.Transcendence.Schanuel.Register.ProductLaws
public import OAI.NumberTheory.Transcendence.Schanuel.Register.GradeLaws
public import OAI.NumberTheory.Transcendence.Schanuel.Return.Projection

/-!
# Admissible states and pairs

We impose a tail estimate and normality relative to the maximal state. An admissible
pair also satisfies the return condition. These properties descend to the high bits.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth
open scoped Alphabet

namespace BackwardExtension

open Register Return Growth.LimitState

variable {ι α β : Type} [StateSpace.Facts] [Finite α] [Finite β]
variable {M : DigitScale ι} [∀ i, (M.arena i).Buffered]
variable {n m : ι → ℕ} {s : RotationTree ι GaussianGL → Prop}
variable {x y x' y' : Register M.toScaledFamily n α}

structure AdmissibleState (x : Register M.toScaledFamily n α) : Prop where
  here : Here (anchor _ _ 1) x
  finance : UniformTail (anchor _ _ 1) x

structure AdmissiblePair (s : RotationTree ι GaussianGL → Prop) (x y : Register M.toScaledFamily n α) : Prop where
  left : AdmissibleState x
  right : AdmissibleState y
  fast : MetricFixed s (pair x y)

lemma admissibleState_iff : AdmissibleState x ↔ Here (anchor _ _ 1) x ∧ UniformTail (anchor _ _ 1) x :=
  ⟨fun h => ⟨h.here,h.finance⟩, fun h => ⟨h.1,h.2⟩⟩

lemma admissibleState_pair {y : Register M.toScaledFamily n β} : AdmissibleState (pair x y) ↔ AdmissibleState x ∧ AdmissibleState y := by
  rw [admissibleState_iff, admissibleState_iff, admissibleState_iff, ← pair_anchor, here_pair,
    Register.pair, Register.pair, finance_relabel_iff (.addEquiv _), finance_pack_iff, and_and_and_comm]

namespace AdmissibleState

lemma band (hx : AdmissibleState x) : x.Band 0 1 := hx.here.band

lemma hot : AdmissibleState (anchor _ _ 1 : Register M.toScaledFamily n α) :=
  ⟨⟨⟨zero_le_one,anchor_mono zero_le_one,le_rfl⟩, .refl _⟩, .refl _⟩

lemma above (hx : AdmissibleState x) (le : x ≤ y) (ht : y ≤ anchor _ _ 1) : AdmissibleState y :=
  ⟨⟨⟨zero_le_one,hx.band.lower.trans le,ht⟩,
    hx.here.normal.trans (hx.here.normal.symm.middle le ht)⟩,
    hx.finance.trans (hx.finance.symm.between_left le ht)⟩

lemma inf (hx : AdmissibleState x) (hy : AdmissibleState y) : AdmissibleState (x ⊓ y) :=
  ⟨⟨hx.band.inf hy.band, hx.here.normal.inf hy.here.normal⟩, by
      simpa only [inf_idem] using hx.finance.inf hy.finance⟩

lemma pair (hx : AdmissibleState x) {y : Register M.toScaledFamily n β} (hy : AdmissibleState y) : AdmissibleState (Register.pair x y) :=
  admissibleState_pair.mpr ⟨hx,hy⟩

lemma highBits (hx : AdmissibleState x) (h : m ≤ n) : AdmissibleState (Register.highBits m x) := by
  rw [admissibleState_iff, ← highBits_anchor h]
  refine ⟨⟨hx.band.highBits h, hx.here.normal.highBits h⟩, ?_⟩
  rw [highBits_grade h, highBits_grade h]
  exact hx.finance.gradeKernel (tile_bitsChart _)

end AdmissibleState

namespace AdmissiblePair

lemma admissibleState (h : AdmissiblePair s x y) : AdmissibleState (pair x y) := h.left.pair h.right

lemma hot : AdmissiblePair s (anchor _ _ 1 : Register M.toScaledFamily n α) (anchor _ _ 1) :=
  ⟨.hot, .hot, by rw [pair_anchor]; exact fast_anchor _ _⟩

variable [Return.Facts]

lemma firm (h : AdmissiblePair s x y) : Firm s (pair x y) :=
  (projectionLaws M).firm_hot h.admissibleState.here h.fast

lemma inf (h : AdmissiblePair s x y) (h' : AdmissiblePair s x' y') : AdmissiblePair s (x ⊓ x') (y ⊓ y') :=
  ⟨h.left.inf h'.left,h.right.inf h'.right, by rw [pair_inf]; exact (h.firm.inf h'.firm).fast⟩

lemma highBits (h : AdmissiblePair s x y) (le : m ≤ n) :
    AdmissiblePair s (Register.highBits m x) (Register.highBits m y) :=
  ⟨h.left.highBits le,h.right.highBits le, by
    rw [← highBits_pair le]
    exact (h.firm.highBits le).fast⟩

lemma above {a b : Register M.toScaledFamily m α}
    (h : AdmissiblePair s a b) (le : m ≤ n)
    (hf : MetricFixed s (pair x y)) (hx : x.Band 0 1) (hy : y.Band 0 1)
    (ha : a ≤ Register.highBits m x) (hb : b ≤ Register.highBits m y) :
    AdmissiblePair s (Register.highBits m x) (Register.highBits m y) := by
  refine ⟨h.left.above ha (hx.highBits le).upper, h.right.above hb (hy.highBits le).upper, ?_⟩
  rw [← highBits_pair le]
  refine ((projectionLaws M).firm_highBits le hf h.fast h.admissibleState.here ?_ ?_).fast
  · exact band_pair.mpr ⟨hx,hy⟩
  · rw [highBits_pair le, pair_le_pair]
    exact ⟨ha,hb⟩

lemma pair (h : AdmissiblePair s x y) {a b : Register M.toScaledFamily n β} (k : AdmissiblePair s a b) :
    AdmissiblePair s (Register.pair x a) (Register.pair y b) :=
  ⟨h.left.pair k.left,h.right.pair k.right,(projectionLaws M).fast_pair h.fast k.fast⟩

end AdmissiblePair
end BackwardExtension
end OAI.NumberTheory.Transcendence.Schanuel
