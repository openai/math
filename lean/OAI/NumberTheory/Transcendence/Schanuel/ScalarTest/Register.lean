module

public import OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.LowBits
import OAI.NumberTheory.Transcendence.Schanuel.DigitPhase.Rounding

/-!
# The decoder on a bus
-/

@[expose] public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth Filter DigitPhase
open scoped Alphabet

variable {ι : Type} {M : DigitScale ι}

namespace ScalarTest

variable [StateSpace.Facts] [DecodingBounds]
variable (W : ScalarTest M) (s : Bool) {L : ι → ℕ}

variable (hL : Broad M L)
include hL

theorem bandTest_band : (W.bandTest s L).Band 0 1 :=
  (W.ray_band s hL).relabel (.addEquiv _)

theorem bandTest_length : (W.bandTest s L).length = 1 :=
  (LimitState.length_relabel (.addEquiv _) _).trans (W.ray_length s hL)

theorem bandTest_inf : W.bandTest true L ⊓ W.bandTest false L = LimitState.anchor _ _ 0 := by
  rw [bandTest, bandTest, ← LimitState.relabel_inf (.addEquiv _), W.ray_inf hL,
    LimitState.relabel_anchor (.addEquiv _)]

theorem map_bandTest {X : ι → Type} [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)]
    {x : StateFamily M.toScaledFamily X} {a} (hc : x.Caps 0 1) (hx : x.Represents a)
    {f : ∀ i, X i → ComplexDigits (L i) Unit} (hf : M.QuasiAdditive f) :
    LimitState.Map f a (W.bandTest s L) ↔ W.Wave x (fun i y => color s (f i y ())) := by
  rw [bandTest, LimitState.map_to_relabel (.addEquiv _)]
  exact W.decode s hL hc hx ((Scale.QuasiAdditiveEquiv.addEquiv (fun _ => ComplexDigits.unit _)).quasi.comp hf)

variable {x : StateFamily M.toScaledFamily (fun i => ComplexDigits (L i) Unit)}

theorem bandTest_le {a} (hc : x.Caps 0 1) (hx : x.Represents a) :
    W.bandTest s L ≤ a ↔ W.Wave x (fun _ y => color s (y ())) :=
  LimitState.map_id_iff.symm.trans (W.map_bandTest s hL hc hx .id)

theorem bandTest_conj : Register.conj (W.bandTest s L) = W.bandTest (!s) L := by
  apply LimitState.eq_of_length_le
  swap
  · rw [Register.length_conj, W.bandTest_length _ hL, W.bandTest_length _ hL]
  obtain ⟨x,hx,hc⟩ := (W.bandTest_band (!s) hL).exists_rep
  rw [Register.conj, LimitState.relabel_le (.addEquiv _), W.map_bandTest s hL hc hx
    ((Scale.QuasiAdditiveEquiv.addEquiv _).symm.quasi)]
  refine (wave_equiv (W.wave_carry hc (2+2) ?_)).mpr
    ((W.bandTest_le (!s) hL hc hx).mp le_rfl)
  exact .of_forall fun _ _ => ⟨color_bar_mem ..,
    (norm_sub_le ..).trans (add_le_add (color_le ..) (color_le ..))⟩

omit [DecodingBounds] in
theorem edge_length_bus [MatrixAction.LocalBound] (hx : x.Caps 0 1)
    {β : ℝ} (hb : β ∈ Set.Icc (0:ℝ) 1)
    {t : ι → ℂ} (ht : ∀ᶠ i in M.U, Real.exp (-(M.k i ^ β)) ≤ ‖t i‖ ∧ ‖t i‖ ≤ 1)
    (h : W.Wave x (fun i y => t i * color s (y ()))) :
    algebraMap ℝ (RealGerm M.U) ((1 - β) / 2) ≤ x.length := by
  rw [← StateFamily.length_run (fun _ => (ComplexDigits.unit _).toEquiv)]
  exact edge_length (W := W) (s := s) hL (hx.run _) hb ht
    (h.negligible.congr (.of_forall fun i =>
      ((W.actionFamily i).pay_run (x i) (ComplexDigits.unit _).toEquiv (t i • color s)).symm))

theorem map_high_bandTest {L' : ι → ℕ} (h : L' ≤ L) (h' : Broad M L')
    {a : Register M.toScaledFamily L' Unit} (ha : a.Band 0 1) :
    LimitState.Map (fun i => ComplexDigits.high (h i)) a (W.bandTest s L) ↔ W.bandTest s L' ≤ a := by
  obtain ⟨x,hx,hc⟩ := ha.exists_rep
  have hf : M.QuasiAdditive (fun i => ComplexDigits.high (α := Unit) (h i)) := .of_additive fun _ => map_add _
  rw [W.map_bandTest s hL hc hx hf, W.bandTest_le s h' hc hx]
  simp only [color_eq, ComplexDigits.high_apply, Line.high_apply, Bits.frac_high]

end ScalarTest

end OAI.NumberTheory.Transcendence.Schanuel
