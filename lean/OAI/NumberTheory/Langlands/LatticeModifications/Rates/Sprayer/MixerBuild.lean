module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Sprayer.MixerPalette
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Ink.InkRipe
import OAI.Analysis.Langlands.Growth.Tactic
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Big

/-!
# Coarse mixer estimates

Use fixed cap T-envelope (the `cap` from Rates) also for log label
sizes of messages and digits. Main drift costs ~η*cap*depth for a stand-in
η, plus a squared probe size over depth.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates.Sprayer

open Real Compression Filter Glaze

private abbrev fog (s : ℝ) := (pot s 0.1)⁻¹

private lemma size {s : ℝ} (hs : Big s) (hk : (patchK : ℝ) ≤ log s) :
    PatchSize (cap s) ((Ink.zoom s).lg ^ 220) (Ink.zoom s).smoke (fog s) := by
  have lg := Ink.zoom_lg hs.1
  refine ⟨?_, ?_, pot s 0.3, ⟨?_, Micro.smoke_pos _, ?_⟩, ?_, ?_⟩ <;>
    growth unfold [Micro.smoke, cap, pot, fog] [hs,hk,lg]

private lemma errors {s : ℝ} (hs : Big s) (u : ℝ) (hu : 0 < u) :
    let T := cap s ^ 6 * u
    let d := depth s u
    0 ≤ T ∧ T < d ∧ drift (cap s) T d (fog s) ≤ u * (pot s 0.003)⁻¹ := by
  refine ⟨?_, ?_, ?_⟩ <;> growth unfold [drift, cap, depth, fog, pot] [hs,hu]

variable {ρ ι : Type} [Fintype ρ] [Fintype ι]

private lemma envelope_card (S : Sprayer ρ ι) :
    log (Nat.card S.envelope) = Fintype.card ρ * log (Nat.card S.label) := by
  change log (Nat.card (ρ → S.label)) = _
  rw [Nat.card_fun, Nat.cast_pow, log_pow, Nat.card_eq_fintype_card]

private lemma dry [RealAPI] (S : Sprayer ρ ι)
    (hs : Big S.s) (hc : S.C ≤ log S.s)
    (hi : Fintype.card ι ≤ log S.s) (hr : realC ≤ log S.s)
    (hl : log (Nat.card S.label) ≤ cap S.s)
    (hn : Fintype.card ρ ≤ cap S.s) :
    S.Dry (fog S.s / 2) := by
  refine ⟨hs.1.le, (pot S.s 0.4)⁻¹, ⟨?_,?_⟩, ?_, ?_, ?_⟩
  · growth unfold [pot] [hs]
  · growth unfold [pot] [hs]
  · growth unfold [spill, fall, cap, pot] [hs, hn]
  · growth unfold [cost, perturb, spill, fall, bulge, zoom, cap, pot]
      [hs,hc,S.C_pos,hn]
  · rw [envelope_card, dimCost, Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    growth unfold [seep, fog, cap, pot] [hs,hi,hr,one_le_realC,hl,hn]

omit [Fintype ρ] [Fintype ι] in
/-- Mixer from the compression, shell and digit inputs. -/
theorem mixer_of_inputs
    [ShellAPI]
    [RealAPI] [ReadAPI] [StructuralAPI] [ShellBaseAPI]
    [Digit.API] [∀ p : Nat.Primes, Fr.API p] [PatchAPI] (f : RaySteam.Fee) :
    MixerAPI := by
  constructor
  intro ι _ _ _ t
  have fire : ∀ᶠ s in atTop, Fired (Ink.zoom s) :=
    (tendsto_comap_iff.mpr Ink.tendsto_zoom_M).eventually ShellAPI.fire
  have high (r : ℝ) := tendsto_log_atTop.eventually (eventually_ge_atTop r)
  filter_upwards [fire, Ink.prepared t ι, big, high (t.width ι).C,
    high (Fintype.card ι), high realC, high patchK] with s hf ready hs hc hi hr hk
  intro ρ _ _ hn level bound
  let S : Sprayer ρ ι := ⟨t,s,level⟩
  have short : log (Nat.card S.label) ≤ cap s :=
    ready.1.trans (by growth unfold [cap,pot] [hs])
  have lg := Ink.zoom_lg hs.1
  have k : S.Palette (cap s) (fog s) := by
    refine ⟨dry S hs hc hi hr short hn, hn, short, ?_, ?_, hf,
      fun i => ready.2 _ (bound i), size hs hk, errors hs⟩
    all_goals
      simp only [S]
      growth unfold [Micro.soot, cap, pot] [hs,lg]
  exact ⟨S.gate, k.works f⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Rates.Sprayer
