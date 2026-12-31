module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Dial.Reel
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Chamber
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Margin
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Knit.Air
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Error

/-! Picker lens in a normalized fog. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

open Filter Pane
open scoped ENNReal Topology
variable [Serre.Available.{0}] {I : Type} {g : PIT.Fog I} {d : Dial g}
variable {A : Type} [GeneralizedBooleanAlgebra A] {μ : A → ℝ} {Ω : A}

namespace Scope

variable (s : Scope μ Ω) (k : s.R.Pick)

/-- Knitting through the picker. -/
abbrev spot (g : PIT.Fog I) :=
  Knit.gauged s.R.U (fun _ => g) (s.R.U.prod g.U) (Knit.prodIndex s.R.U g.U)
    (fun t => μ (s.mask k t)) (fun t => s.cell_pos (k t))

abbrev lens (g : PIT.Fog I) := (s.spot k g).air

variable {X : g.world}

lemma covers_iff (S T : s.R.T → Sb X) :
    Covers s k S T ↔ (s.lens k g).cut S ≤ (s.lens k g).cut T :=
  ((s.spot k g).cut_le S T).symm

lemma lens_mono {S T : s.R.T → Sb X} (h : ∀ᶠ t in s.R.U.f, S t ≤ T t) :
    (s.lens k g).cut S ≤ (s.lens k g).cut T :=
  (s.spot k g).cut_mono h

lemma lens_eq {S T : s.R.T → Sb X} (h : ∀ᶠ t in s.R.U.f, S t = T t) :
    (s.lens k g).cut S = (s.lens k g).cut T :=
  (s.spot k g).cut_congr h

def Faint (L M : s.R.T → BL (d.roll X)) :=
  Tendsto (fun t => gap (L t) (M t) / μ (s.mask k t)) s.R.U.f (𝓝 0)

variable {s k} {L M N : s.R.T → BL (d.roll X)}

lemma faint_fee (flat : d.Flat X) (l : ∀ᶠ t in s.R.U.f, L t ≤ BL.base _) :
    s.Faint k L M ↔
      Tendsto (fun t => fee g ((d.get (L t)).defect (d.get (M t))) /
        ENNReal.ofReal (μ (s.mask k t))) s.R.U.f (𝓝 0) := by
  constructor
  · intro h
    refine (ENNReal.ofReal_zero ▸ ?_)
    refine ((ENNReal.continuous_ofReal.tendsto _).comp h).congr' ?_
    filter_upwards [l] with t ht
    rw [Function.comp_apply]
    rw [ENNReal.ofReal_div_of_pos (s.cell_pos (k t)), flat.gap_fee ht]
  · intro h
    rw [Faint, ← ENNReal.toReal_zero]
    refine ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h).congr' ?_
    filter_upwards [l] with t ht
    rw [Function.comp_apply]
    rw [← flat.gap_fee ht, ENNReal.toReal_div,
      ENNReal.toReal_ofReal (gap_nonneg ..), ENNReal.toReal_ofReal (s.nonneg _)]

lemma Faint.le (h : s.Faint k L M) (flat : d.Flat X)
    (l : ∀ᶠ t in s.R.U.f, L t ≤ BL.base _) :
    (s.lens k g).cut (fun t => d.get (L t)) ≤ (s.lens k g).cut (fun t => d.get (M t)) :=
  (s.covers_iff ..).mp (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((faint_fee flat l).mp h) (fun _ => zero_le)
    (fun _ => ENNReal.div_le_div_right (ν_le_fee ..) _))

private lemma out {m : ℕ} (hd : d.Valid) {S T : Sb X}
    (h : (d.τ (m*d.W) _).push S ≤ T) : Pulse.Out g.τ m (S.defect T) := by
  obtain ⟨f,e,epi⟩ := exists_report T S.incl S.range_incl.le
  rw [Pulse.Out, hd.beat_eq, ← (epi S.range_incl).cancel,
    ← d.natural, Mor.seq_zero, ← Mor.range_le_ker_iff, e,
    ← Mor.push_le_iff, ← Mor.range_seq, d.natural, Mor.range_seq, Sb.range_incl]
  exact h

lemma faint_of_le (flat : d.Flat X)
    (l : ∀ᶠ t in s.R.U.f, L t ≤ BL.base _)
    (w : ℝ) (short : ∀ᶠ t in s.R.U.f, shift (L t) (-w) ≤ M t)
    (h : (s.lens k g).cut (fun t => d.get (L t)) ≤ (s.lens k g).cut (fun t => d.get (M t))) :
    s.Faint k L M := by
  obtain ⟨m,hm⟩ := flat.valid.exists_mul w
  apply (faint_fee flat l).mpr
  have hf := ENNReal.Tendsto.const_mul (a := m) ((s.covers_iff ..).mpr h)
    (Or.inr (ENNReal.natCast_ne_top _))
  rw [mul_zero] at hf
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hf
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [l,short] with t lt ht
  rw [← mul_div_assoc]
  refine ENNReal.div_le_div_right (fee_le g (out flat.valid ?_)) _
  rw [← flat.get_move_neg (mul_nonneg (Nat.cast_nonneg _) flat.valid.pos.le) lt]
  exact d.get_mono ((shift_mono_right _ (neg_le_neg hm)).trans ht)

lemma Faint.trans (h : s.Faint k L M) (j : s.Faint k M N) : s.Faint k L N := by
  unfold Faint at *
  have t := h.add j
  rw [add_zero] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
    (fun _ => div_nonneg (gap_nonneg ..) (s.nonneg _)) ?_
  intro u
  dsimp only
  rw [← add_div]
  exact div_le_div_of_nonneg_right (gap_triangle ..) (s.nonneg _)

lemma faint_mono (h : s.Faint k L M)
    {L' M' : s.R.T → BL (d.roll X)}
    (t : ∀ᶠ i in s.R.U.f, gap (L' i) (M' i) ≤ gap (L i) (M i)) :
    s.Faint k L' M' :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => div_nonneg (gap_nonneg ..) (s.nonneg _))
    (t.mono fun _ h => div_le_div_of_nonneg_right h (s.nonneg _))

end Scope
end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
