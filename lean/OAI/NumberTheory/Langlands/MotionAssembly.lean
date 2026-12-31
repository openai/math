module

public import OAI.NumberTheory.Langlands.MotionSpectrum
public import OAI.NumberTheory.Langlands.FundamentalCurve.SpectrumBound
public import OAI.NumberTheory.Langlands.RunAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalSaturationAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.FocusAPI.RenewalFocusAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.WaveHave
public import OAI.NumberTheory.Langlands.Prices
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModesAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.SlotSetup.SetupHeight
import OAI.NumberTheory.Langlands.FundamentalCurve.IntegralAssembly
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.AlignmentEnergy
import OAI.NumberTheory.Langlands.HilbRep.ModeDecomp
import OAI.NumberTheory.Langlands.XParity

/-!
# Assembly of spectral statements at a Lie level
-/

public section

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory
open scoped ENNReal

namespace HilbRep.TimeDecomp

variable {G : Type*} [Group G] [TopologicalSpace G]
    {H : HilbRep (TimeGroup G)} (d : H.TimeDecomp) (hu : H.Unitary)
    (Q : QuatStr H) (hc : ∀ z x, Q.J (H.ρ z x) = H.ρ z (Q.J x))

include hu hc

lemma mult_dual (p : TimeMode G) : d.mult p.dual = d.mult p := by
  rw [← d.finrank_from hu, ← d.finrank_from hu]
  refine (H.from_dual Q hc _ _ ?_).symm
  have h := p.dual.irred_iso
  rw [p.irred_dual] at h
  exact (p.irred_iso.dual.symm.trans p.irred.rep_dual.symm).trans h

lemma even_mult {p : TimeMode G} (hp : p.DefinedOverReal) : Even (d.mult p) := by
  rw [← d.finrank_from hu]
  obtain ⟨c, h, hc'⟩ := hp
  exact AntiHom.even p.act H.rep c Q.J.toLinearEquiv hc' hc h Q.sq

end HilbRep.TimeDecomp

namespace FundamentalCurve

open ArithmeticIntersections ED

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]

section

variable {R : Arith} {P : PrimePlaces R}

variable [Division] [BesselAPI] [FocusAPI] [R.NeutralTensor]
  [ModesTheory.{0}] [SetupPricesAPI]

theorem runnerBound {L : ℝ} {t : Tape P L} {l : t.Label G}
    {m : PrimeMotion P G} {s : Scalar R}
    (hl : l.RunSetup m) (hs : s.Valid) (close : Bool) :
    SpectrumBound (modeMeasure m.retainedᶜ m.law) l.RegularLSC l.slotCost (m.heightRep s close) where
  wave := waveSpectrum hl.prices.spectral.spectrum
  admits f lsc hf := by
    have h := hl.prices
    rw [← h.spectral.eq_spectralEnergy f.signal.isSignal f.signal.nonneg] at hf ⊢
    have he : l.RegularLSC f := ⟨(h.energy_ne_top f).mp hf.ne, lsc⟩
    exact ⟨he,h.cost he.eligible⟩
  small _ hu := by
    obtain ⟨f, hf, _, hp, _, hs, _⟩ := FocusAPI.narrow hl hu one_pos
    exact ⟨f, hf, hp, hs⟩
  unitary := m.unitary_heightRep _ _
  bessel _ := (BesselAPI.claims hl hs).bessel close

end

open WireSys in
private lemma exists_inclusion
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {G : Type} [Group G] [TopologicalSpace G]
    {X Y : Submodule ℂ V} [CompleteSpace X] [CompleteSpace Y]
    (a : UAct G X) (b : UAct G Y) (h : X ≤ Y)
    (hm : ∀ z x y, Subtype.val x = Subtype.val y →
      (a.rep.ρ z⁻¹ x).val = (b.rep.ρ z⁻¹ y).val) :
    ∃ f : a.rep →ₗᵢ[ℂ] b.rep,
      (∀ x, (f x).val = x.val) ∧
      ∀ z x, f (a.rep.ρ z x) = b.rep.ρ z (f x) := by
  refine ⟨⟨Submodule.inclusion h, fun _ => rfl⟩, fun x => rfl, ?_⟩
  intro z x
  apply Subtype.ext
  rw [← inv_inv z]
  exact hm _ x (Submodule.inclusion h x) rfl

variable [Division] [HaveLevelWave] [RunAPI] [AttainmentAPI]
  [BesselAPI] [SaturationAPI]

theorem motionSpectrum_of_bound {B : Base} [B.Valid] [B.R.NeutralTensor]
    {m : PrimeMotion B.P G} (hm : m.IsLevel) (hs : Scalar.Valid B.scalar)
    (hb : ∀ {L : ℝ} {t : Tape B.P L} {l : t.Label G}, l.RunSetup m → ∀ c : Bool,
      SpectrumBound (modeMeasure m.retainedᶜ m.law) l.RegularLSC l.slotCost
        (m.heightRep B.scalar c))
    (hi : ∃ f : m.heightRep B.scalar false →ₗᵢ[ℂ] m.heightRep B.scalar true,
      (∀ x, (f x).val = x.val) ∧
      ∀ z x, f ((m.heightRep B.scalar false).ρ z x) = (m.heightRep B.scalar true).ρ z (f x))
    (close : Bool) :
    MotionSpectrum m B.scalar close := by
  obtain ⟨t, l, hl⟩ := hm.exists_runSetup
  obtain ⟨i, eq, he⟩ := hi
  have ha := AttainmentAPI.attains hm
  let M := modeMeasure m.retainedᶜ m.law
  have hA (p : TimeMode G) (hp : 0 < p.cost M) :
      (m.heightRep B.scalar close).Attains p (4 * p.cost M) := by
    cases close with
    | false => exact ha p hp
    | true => exact attains_transfer (ha p hp) i he
  let := m.toWave
  have b := hb hl close
  obtain ⟨d⟩ := b.timeDecomp
  obtain ⟨Q, fit, hc⟩ :=
    (SaturationAPI.claims B.exists_ec hl hs close).quaternion (b.denseWaves hA)
  have mult d' p := b.predicted_eq hA d' p (d'.mult_dual b.unitary Q hc _)
  refine
    { height := ?_
      realizes := ⟨b.unitary, d, fun p => ?_⟩
      mult := mult
      even := fun d' _ => d'.even_mult b.unitary Q hc
      energy := d.exactEnergy b.unitary b.wave (mult d)
      separable := (BesselAPI.claims hl hs).separable close
      quaternion := ⟨Q, fit, hc⟩
      pair_finrank := b.pair_finrank hA
      hasWaves := fun h p => (hb h close).hasWaves hA p }
  · refine le_antisymm (fun x hx => ?_) (fun x hx => ?_)
    · exact (show _ = x from eq ⟨x, hx⟩) ▸ (i ⟨x, hx⟩).property
    · obtain ⟨y, hy⟩ := (hb hl true).surjective ((hb hl false).pair_finrank ha) i he ⟨x, hx⟩
      rw [← show _ = x from (eq y).symm.trans (congrArg Subtype.val hy)]
      exact y.property
  · rw [freq_level_eq m b.wave, mult d, ENNReal.ofReal_natCast]

theorem haveMotionSpectrum [ModesTheory.{0}] [FocusAPI] [SetupPricesAPI]
    [Jet.SetupAPI] [OptimizationAPI] [HeightAPI]
    (sv : ∀ (B : Base) [B.Valid], Scalar.Valid B.scalar) :
    HaveMotionSpectrum := by
  constructor
  intro B _ _ G _ _ _ _ _ m hm
  refine motionSpectrum_of_bound hm (sv _) (fun h => runnerBound h (sv _)) ?_
  obtain ⟨_,_,hl⟩ := hm.exists_runSetup
  have := hl.ambient
  have setup c : m.D.HeightSetup B.scalar c :=
    (hl.toPhase.slotSetup hl.full).heightSetup (sv _) _ (fun _ => hl.form)
  have le := (setup true).inclusion le_rfl (show false ≤ true from by decide)
  have match' := (setup false).match_of_le (setup true) le_rfl (by decide)
  exact exists_inclusion (m.D.heightAct ..) (m.D.heightAct ..) le.le
    (fun z => match' z z rfl fun _ _ _ => rfl)

end FundamentalCurve
end OAI.NumberTheory.Langlands
