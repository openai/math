module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ArchFloor
import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Pulse.LongPulse
import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData.WavePair
import OAI.NumberTheory.Langlands.ParamBasic

/-!
# Long pulse pressure
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
open Filter Topology GlobalLanglandsGroup

namespace Pulse

private def baseLine (p : Pulse) : ℝ := p.arch 0 + p.arch 1

private lemma long_residual (μ : ℂ) (hμ : 0 ≤ μ.re) :
    Tendsto (fun n => (2 * (long n).arch μ - (long n).baseLine) / (long n).energy)
      atTop (𝓝 (residual μ)) := by
  unfold residual baseLine
  refine (((long_arch hμ).const_mul 2).sub (long_arch (a := 1) (by simp))).congr ?_
  intro n
  ring

private lemma long_tally (m : Multiset ℂ) (hm : ∀ μ ∈ m, 0 ≤ μ.re) :
    Tendsto (fun n => (2 * tally m (long n).arch - m.card * (long n).baseLine) / (long n).energy)
      atTop (𝓝 (tally m residual)) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons μ m ih =>
    rw [tally_cons]
    refine ((long_residual μ (hm _ (by simp))).add
      (ih fun x hx => hm x (Multiset.mem_cons_of_mem hx))).congr ?_
    intro n
    rw [tally_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    ring

end Pulse

open Pulse

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ}

section
namespace ProbeData

variable {S : OpenSubgroup (AbsGal ℚ)} {d : ProbeData ι S}

lemma mix_mono (a : S) {b c : d.I → d.J → ℝ} (h : ∀ i j, b i j ≤ c i j) :
    d.mix a b ≤ d.mix a c :=
  Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (h i j) (by positivity)

lemma Basic.mix_const (h : d.Basic) (a : S) (r : ℝ) :
    d.mix a (fun _ _ => r) = r := by
  simp only [mix, ← Finset.sum_mul, ← Finset.mul_sum, h.unit_x, h.unit_y, mul_one, one_mul]

lemma Basic.mix_le (h : d.Basic) (a : S) (b : d.I → d.J → ℝ) {r : ℝ}
    (hr : ∀ i j, r ≤ b i j) : r ≤ d.mix a b :=
  (h.mix_const a r).symm.trans_le (mix_mono a hr)

lemma mix_sub_mul_add (a : S) (b : d.I → d.J → ℝ) (h : d.Basic) (δ r s : ℝ) :
    d.mix a (fun i j => (b i j - δ) * r + s) = (d.mix a b - δ) * r + s := by
  conv_rhs =>
    rw [← h.mix_const a δ, ← h.mix_const a s]
  simp only [mix, mul_add, ← mul_assoc, mul_sub, Finset.sum_add_distrib,
    ← Finset.sum_mul, Finset.sum_sub_distrib]

end ProbeData
end

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [HasLoc K] [Stabilizers K] [PeriodRings]

namespace ProbeData.Primed
variable {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
    {d : ProbeData ι (fieldMask e)} {P : d.I ⊕ d.J → Param (ZF K e)}

omit [HasLoc K] in
lemma dim (h : d.Primed P) (i) : (P i).dim = d.size i := by
  simpa only [face, fieldMask.compact, Param.dim_comp] using (h.matches' i).dim

variable [GammaLaws K]

private lemma long_price (h : d.Primed P) (i j) :
    Tendsto (fun n => (d.charge P (long n) i j - (long n).baseLine) / (long n).energy)
      atTop (𝓝 (d.price P i j)) := by
  have hc := (GammaLaws.rules e).card (d.duo P i j)
  rw [show (d.duo P i j).dim = _ by rw [duo, Param.dim_mul, Param.dim_dual, h.dim, h.dim]] at hc
  unfold price score charge
  rw [div_div]
  have hn : (Module.finrank ℚ F : ℝ) * (d.size (.inl i) * (d.size (.inr j) : ℝ)) ≠ 0 := by
    have := h.size_pos (.inl i)
    have := h.size_pos (.inr j)
    have : 0 < Module.finrank ℚ F := Module.finrank_pos
    positivity
  refine ((long_tally _ ((GammaLaws.rules e).re (h.unitary_duo i j))).div_const _).congr ?_
  intro n
  rw [hc, Nat.cast_mul, Nat.cast_mul, div_right_comm, sub_div, mul_div_cancel_left₀ _ hn]

variable [MeasurableSpace K] [BorelSpace K] [LocCompatible K]
    {D : Param K → EulerData ℚ}

private lemma long_clear (hD : ReadsArch D) (L : ∀ q, Port K q) [Clearing D L]
    (h : d.Primed P) {b} (hb : ∀ a, b ≤ d.mix a (d.price P)) {c} (hc : c < b) :
    ∀ᶠ n in atTop, Clear L d (d.face P) (long n) (c * (long n).energy + (long n).baseLine) := by
  have he : ∀ᶠ n in atTop, ∀ i j,
      (d.price P i j - (b-c)) * (long n).energy + (long n).baseLine ≤
        d.charge P (long n) i j := by
    simp only [eventually_all]
    intro i j
    have hlt : d.price P i j - (b-c) < d.price P i j := by linarith
    filter_upwards [(h.long_price i j).eventually (lt_mem_nhds hlt)] with n hn
    exact le_sub_iff_add_le.mp ((lt_div_iff₀ (long_energy n)).mp hn).le
  filter_upwards [he] with n hn
  apply Clearing.clear (D := D) h.toReady (long_basic n)
  refine h.floor hD (long_basic n) (fun a => ?_)
  apply le_trans _ (mix_mono a hn)
  rw [mix_sub_mul_add _ _ h.toBasic]
  exact add_le_add_left (mul_le_mul_of_nonneg_right (by linarith [hb a]) (long_energy n).le) _

end ProbeData.Primed

variable [MeasurableSpace K] [BorelSpace K] [LocCompatible K]
    [GammaLaws K] {D : Param K → EulerData ℚ}

theorem archPressure (hD : ReadsArch D) (L : ∀ q, Port K q) [Clearing D L] :
    ArchPressure L := by
  refine ⟨?_⟩
  intro ℓ _ ι F _ _ e d P h b hb
  constructor
  · apply le_of_forall_lt_imp_le_of_dense
    intro c hc
    obtain ⟨n, hn⟩ := (h.long_clear hD L hb hc).exists
    have hi := hn.plain
    unfold baseLine archRate at hi
    exact (mul_le_mul_iff_left₀ (long_energy n)).mp (by linarith)
  · intro q t z hv hs ε hε
    apply le_of_forall_lt_imp_le_of_dense
    intro c hc
    have ht : Tendsto (fun n => weight (long n) q t.n / (long n).energy)
        atTop (𝓝 (chime q t.n)) := by
      simp_rw [weight, mul_div_assoc _ ((long _).corr _).re]
      simpa [chime] using (long_corr (delay q t.n)).const_mul (chime q t.n)
    refine ge_of_tendsto (tendsto_const_nhds.add (ht.mul_const _)) ?_
    filter_upwards [h.long_clear hD L hb hc] with n hn
    have hi := hn.marked hv hs ε hε
    unfold baseLine archRate at hi
    apply (mul_le_mul_iff_left₀ (long_energy n)).mp
    rw [add_mul, mul_right_comm (_ / _), div_mul_cancel₀ _ (long_energy n).ne']
    linarith

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
