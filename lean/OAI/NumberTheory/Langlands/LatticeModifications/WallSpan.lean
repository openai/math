module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Band
public import OAI.NumberTheory.Langlands.LatticeModifications.Arrangement.Profile
public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Width

/-!
# From jump lengths to wall widths
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {p : ℕ} {Leg : Type}

namespace ClockData

variable {c : ClockData Leg} {t : c.Color}

lemma Before.span_lt {a b : Leg} (h : c.Before t a b) :
    c.span (c.len t) (.inl a) < c.span (c.len t) (.inl b) := by
  rw [span_inl,span_inl]
  exact add_lt_add (Real.exp_lt_exp.mpr (h _ _)) (Real.exp_lt_exp.mpr (h _ _))

lemma Spread.span_lt (h : c.Spread (Real.log p) t) (hp : 0 < p) (a b : Leg) :
    c.span (c.len t) (.inl a) < (p:ℝ) * c.span (c.len t) (.inl b) := by
  have hh (i j) : c.len t ⟨.inl a,i⟩ < (p:ℝ) * c.len t ⟨.inl b,j⟩ := by
    have := Real.exp_lt_exp.mpr (sub_lt_iff_lt_add.mp (h a i b j))
    rwa [Real.exp_add,Real.exp_log (Nat.cast_pos.mpr hp)] at this
  rw [span_inl,span_inl,mul_add]
  exact add_lt_add (hh _ _) (hh _ _)

end ClockData

namespace Arrangement

variable {n : ℕ} {E : Type} (A : Arrangement n E Leg)

def wallWidth : (A.clock.Jump → ℝ) →ₗ[ℝ] (A.profile.Panel → ℝ) :=
  LinearMap.pi fun j => (LinearMap.proj (A.panelEquiv j)).comp A.clock.span

lemma wallWidth_apply (x) (j) : A.wallWidth x j = A.clock.span x (A.panelEquiv j) := rfl

lemma inBand_wallWidth {t : A.clock.Color} (hp : 0 < p)
    (ho : A.clock.Strict A.order t)
    (hs : A.clock.Spread (Real.log p) t) :
    Wall.InBand p (A.wallWidth (A.clock.len t)) where
  pos _ := ho.basic.span_pos _
  mono _ _ h := ((A.order_pairwise _).mp ho.pairwise _ _ h).span_lt
  ratio _ _ := hs.span_lt hp _ _

end Arrangement
end OAI.NumberTheory.Langlands.LatticeModifications
