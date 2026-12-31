module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.WireLaws
import OAI.NumberTheory.Langlands.FundamentalCurve.WireBasic

/-!
# Token profiles

Attainment of lower and upper bounds by a size-one wire endomorphism.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch
open scoped Ac

variable {G : Ground} {A : Arena G} {k : Type} [Field k]

structure Bounds {M : Type} [AddCommGroup M] (s : Scores A M)
    (a b : G.Pt → ℝ) (f g : M) : Prop where
  strict : s.Strict f
  low (x) : a x ≤ s.depth (A.inc x) f
  high (x) : -↑(b x) ≤ s.depth (A.inc x) g
  wander (p) : A.Wandering p → 0 ≤ s.depth p g


def Token (W : Wires A k) (a b : G.Pt → ℝ) : Prop :=
  ∃ X, W.size X = 1 ∧ ∃ e : IsoA X X, Bounds W.score a b e.hom e.inv

namespace Token

variable {W : Wires A k} {a b c d : G.Pt → ℝ}

theorem mono (h : Token W a b) (l : c ≤ a) (u : b ≤ d) : Token W c d :=
  let ⟨_,r,_,t⟩ := h
  ⟨_,r,_,t.strict, fun x => (EReal.coe_le_coe (l x)).trans (t.low x),
   fun x => (EReal.neg_le_neg_iff.mpr (EReal.coe_le_coe (u x))).trans (t.high x), t.wander⟩

variable [W.Laws]

theorem zero : Token W 0 0 := by
  have h := (W.clear_aid (tUnit _)).strict
  exact ⟨_, W.size_unit, IsoA.refl _, h,
    fun x => (by rw [Pi.zero_apply,EReal.coe_zero]; exact (h.strictAt _).ok),
    fun x => (by rw [Pi.zero_apply,EReal.coe_zero,neg_zero]; exact (h.strictAt _).ok),
    fun p _ => (h.strictAt p).ok⟩


theorem add (h : Token W a b) (z : Token W c d) :
    Token W (a+c) (b+d) := by
  obtain ⟨X,r,e,t⟩ := h
  obtain ⟨Y,s,i,u⟩ := z
  have upper (p) := W.depth_tensor p ((W.inverse e).rat t.strict.rat)
    ((W.inverse i).rat u.strict.rat)
  refine ⟨X ⊗ₒ Y, by rw [W.size_tensor,r,s,one_mul], e.tensor i,
    t.strict.tensor u.strict, fun x => ?_, fun x => ?_, fun p hp => ?_⟩
  · rw [Pi.add_apply,EReal.coe_add]
    exact (add_le_add (t.low x) (u.low x)).trans (W.depth_tensor _ t.strict.rat u.strict.rat)
  · rw [Pi.add_apply,← EReal.coe_neg,neg_add,EReal.coe_add,EReal.coe_neg,EReal.coe_neg]
    exact (add_le_add (t.high x) (u.high x)).trans (upper _)
  · exact (add_nonneg (t.wander p hp) (u.wander p hp)).trans (upper _)


theorem nsmul (h : Token W a b) (n : ℕ) : Token W (n • a) (n • b) := by
  induction n with
  | zero => rw [zero_smul,zero_smul]; exact zero
  | succ n ih => rw [succ_nsmul,succ_nsmul]; exact ih.add h

end Token

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch

