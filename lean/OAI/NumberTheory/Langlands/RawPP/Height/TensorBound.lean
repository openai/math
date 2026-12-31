module

public import OAI.NumberTheory.Langlands.PacketArray
public import OAI.NumberTheory.Langlands.RawPP.Height
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import OAI.NumberTheory.Langlands.ArrayBasic

/-!
Convenience lemmas for passing tensor height bounds to limits.
No finiteness hypotheses on the input costs: the problematic product
of zero and infinity will only occur when the output predicate is trivial.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.RawPP.Height

open ArithmeticIntersections.Packet Filter Topology
open scoped ENNReal

variable {S : RankPP Mat ℝ} {a b : Mat}

/-- Both rectangle bounds with cost allowances on the inputs. -/
structure TensorBound (h : S.Height) (p : S.pred a) (q : S.pred b) (x y : ℝ≥0∞) : Prop where
  rect : h (S.rect p q) ≤
    ENNReal.ofReal (S.len p) * y +
    ENNReal.ofReal (S.len q) * x
  corect : h (S.corect p q) ≤
    ENNReal.ofReal (S.len (⊤ : S.pred a) - S.len p) * y +
    ENNReal.ofReal (S.len (⊤ : S.pred b) - S.len q) * x

namespace TensorBound

variable {h : S.Height} {p : S.pred a} {q : S.pred b} {x y : ℝ≥0∞}

theorem mono (H : h.TensorBound p q x y) {x' y' : ℝ≥0∞} (hx : x ≤ x') (hy : y ≤ y') :
    h.TensorBound p q x' y' :=
  ⟨H.rect.trans (by gcongr), H.corect.trans (by gcongr)⟩


theorem of_pos
    (r : 0 < S.len p → 0 < S.len q → h (S.rect p q) ≤
      ENNReal.ofReal (S.len p) * y + ENNReal.ofReal (S.len q) * x)
    (d : 0 < S.len (⊤ : S.pred a) - S.len p →
      0 < S.len (⊤ : S.pred b) - S.len q →
      h (S.corect p q) ≤
        ENNReal.ofReal (S.len (⊤ : S.pred a) - S.len p) * y +
        ENNReal.ofReal (S.len (⊤ : S.pred b) - S.len q) * x) :
    h.TensorBound p q x y := by
  constructor
  · obtain rfl|hp := eq_or_ne p ⊥
    · simp
    obtain rfl|hq := eq_or_ne q ⊥
    · simp
    exact r (by simpa using S.strict (bot_lt_iff_ne_bot.mpr hp))
      (by simpa using S.strict (bot_lt_iff_ne_bot.mpr hq))
  · obtain rfl|hp := eq_or_ne p ⊤
    · simp
    obtain rfl|hq := eq_or_ne q ⊤
    · simp
    exact d (sub_pos.mpr (S.strict (lt_top_iff_ne_top.mpr hp)))
      (sub_pos.mpr (S.strict (lt_top_iff_ne_top.mpr hq)))

variable {I : Type*} {l : Filter I}

private theorem tendstoMul {f : I → ℝ} {r} {g : I → ℝ≥0∞}
    (tf : Tendsto f l (𝓝 r)) (hr : 0 < r) (tg : Tendsto g l (𝓝 x)) :
    Tendsto (fun i => ENNReal.ofReal (f i) * g i) l (𝓝 (ENNReal.ofReal r * x)) :=
  ENNReal.Tendsto.mul (ENNReal.tendsto_ofReal tf) (.inl (ENNReal.ofReal_pos.mpr hr).ne')
    tg (.inr ENNReal.ofReal_ne_top)


theorem of_limit {T : I → RankPP Mat ℝ} {k : ∀ i, (T i).Height}
    {P : ∀ i, (T i).pred a} {Q : ∀ i, (T i).pred b} {X Y : I → ℝ≥0∞}
    (hx : Tendsto X l (𝓝 x)) (hy : Tendsto Y l (𝓝 y))
    (hp : Tendsto (fun i => (T i).len (P i)) l (𝓝 (S.len p)))
    (hq : Tendsto (fun i => (T i).len (Q i)) l (𝓝 (S.len q)))
    (ht : ∀ c : Mat, Tendsto (fun i => (T i).len (⊤ : (T i).pred c)) l (𝓝 (S.len (⊤ : S.pred c))))
    (H : ∀ᶠ i in l, (k i).TensorBound (P i) (Q i) (X i) (Y i))
    (r : ∀ {f z}, Tendsto f l (𝓝 z) →
      (∀ᶠ i in l, k i ((T i).rect (P i) (Q i)) ≤ f i) → h (S.rect p q) ≤ z)
    (d : ∀ {f z}, Tendsto f l (𝓝 z) →
      (∀ᶠ i in l, k i ((T i).corect (P i) (Q i)) ≤ f i) → h (S.corect p q) ≤ z) :
    h.TensorBound p q x y := by
  apply of_pos
  · intro A B
    exact r ((tendstoMul hp A hy).add (tendstoMul hq B hx)) (H.mono fun _ hi => hi.rect)
  · intro A B
    exact d ((tendstoMul ((ht a).sub hp) A hy).add (tendstoMul ((ht b).sub hq) B hx))
      (H.mono fun _ hi => hi.corect)

end TensorBound
end OAI.NumberTheory.Langlands.RawPP.Height
