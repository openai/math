module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Pattern

/-!
# Continuation of a stencil to all widths
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac
open ArithmeticIntersections FundamentalCurve

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {A : T.Atlas}
  [A.Valid] (r : Reed A) {X : B.R.N}

variable {w v u : NNReal}

section

variable (A)
omit [B.R.NeutralTensor]

private theorem rad_seq (h : w ≤ v) (k : v ≤ u) (i) :
    A.rad i w.prop v.prop ≫ₐ A.rad i v.prop u.prop = A.rad i w.prop u.prop :=
  A.tapeValid.radT_trans (by simp [A.uses]) w.prop h k

private theorem rad_square {v' : NNReal} (h : w ≤ v) (k : w ≤ v')
    (m : (v : ℝ) - w = u - (v' : ℝ)) (i j) :
    A.rad i w.prop v.prop ≫ₐ A.rad j v.prop u.prop =
      A.rad j w.prop v'.prop ≫ₐ A.rad i v'.prop u.prop :=
  A.tapeValid.radT_comm (by simp [A.uses]) (by simp [A.uses]) w.prop h k m

end

/-- Pull the pattern back from a sufficiently large width. -/
def imprint (w : NNReal) (s : Motif T X) : (duo T).pred (A.tapeWire w ⊗ₒ X) :=
  let v : NNReal := max w s.extent.mass.toNNReal
  (duo T).pre (A.rad (Classical.arbitrary _) w.prop v.prop ▷ₐ X) (r.pattern v s)

variable [HaveDiagLength] [B.Valid] [T.Valid] [SecondCountableTopology T.K]
variable {s : Motif T X}

theorem imprint_eq (h : w ≤ v) (hs : s.extent.mass ≤ v) (i) :
    r.imprint w s =
      (duo T).pre (A.rad i w.prop v.prop ▷ₐ X) (r.pattern v s) := by
  let t := max w s.extent.mass.toNNReal
  have ht : w ≤ t := le_max_left ..
  have hst : s.extent.mass ≤ t := Real.toNNReal_le_iff_le_coe.mp (le_max_right ..)
  let u := v + t - w
  have m : (t : ℝ) - w = u - (v : ℝ) := by
    rw [NNReal.coe_sub (h.trans le_self_add), NNReal.coe_add]; ring
  have hu : v ≤ u := NNReal.coe_le_coe.mp (by linarith only [m, NNReal.coe_le_coe.mpr ht])
  have ku : t ≤ u := NNReal.coe_le_coe.mp (by linarith only [m, NNReal.coe_le_coe.mpr h])
  let j := Classical.arbitrary Nat.Primes
  change (duo T).pre (A.rad j w.prop t.prop ▷ₐ X) (r.pattern t s) = _
  rw [← r.rad_pattern hst ku i le_rfl, ← r.rad_pattern hs hu j le_rfl,
    ← (duo T).pre_seq, ← (duo T).pre_seq, ← wr_seq, ← wr_seq, rad_square A ht h m]

theorem imprint_broad (hs : s.extent.mass ≤ w) : r.imprint w s = r.pattern w s := by
  rw [r.imprint_eq le_rfl hs (Classical.arbitrary _), r.rad_pattern hs le_rfl _ le_rfl]

open Filter

theorem imprint_eventually (s : Motif T X) :
    ∀ᶠ v : NNReal in atTop, r.imprint v s = r.pattern v s := by
  filter_upwards [eventually_ge_atTop s.extent.mass.toNNReal] with v hv
  exact r.imprint_broad (Real.toNNReal_le_iff_le_coe.mp hv)

theorem rad_imprint (h : w ≤ v) (i) (s : Motif T X) :
    (duo T).pre (A.rad i w.prop v.prop ▷ₐ X) (r.imprint v s) = r.imprint w s := by
  let u := max v s.extent.mass.toNNReal
  have k : v ≤ u := le_max_left ..
  have hs : s.extent.mass ≤ u := Real.toNNReal_le_iff_le_coe.mp (le_max_right ..)
  rw [r.imprint_eq k hs i, r.imprint_eq (h.trans k) hs i, ← (duo T).pre_seq,
    ← wr_seq, rad_seq A h k]

theorem imprint_meet (w : NNReal) (s t : Motif T X) :
    r.imprint w (s.meet t) = r.imprint w s ⊓ r.imprint w t := by
  obtain ⟨v,h,hs,ht,hb⟩ := ((eventually_ge_atTop w).and ((r.imprint_eventually s).and
    ((r.imprint_eventually t).and (r.imprint_eventually (s.meet t))))).exists
  let i := Classical.arbitrary Nat.Primes
  rw [← r.rad_imprint h i (s.meet t), ← r.rad_imprint h i s, ← r.rad_imprint h i t,
    hs, ht, hb, pattern_meet, (duo T).pre_inf]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
