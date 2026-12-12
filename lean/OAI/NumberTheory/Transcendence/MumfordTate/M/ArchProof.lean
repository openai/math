module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.ArchReady
public import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkReader
public import OAI.NumberTheory.Transcendence.MumfordTate.M.PeriodODE
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Empty

/-!
# Archimedean completion

Combine the adapted frame theorem with the marking computation.
-/

public section

open AlgebraicGeometry Matrix

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

open Betti Curves Groups

local notation "s₀" => algebraMap ℚ ℂ

namespace Setup

variable [StiffGeometry] {S : Setup} {p : Nat.Primes}

lemma mark_sum (h : S.Prepared) {v} (hv : h.integral.coords v = S.P.η) :
    ∑ i, S.P.ηC i • S.hereCoeff ℚ ℂ (S.b i) = S.hereCoeff ℤ ℂ v := by
  have hc : S.hereCoeff ℚ ℂ (S.hereCoeff ℤ ℚ v) = S.hereCoeff ℤ ℂ v :=
    Cell.castB_castB ..
  rw [← hc, ← S.b.sum_repr (S.hereCoeff ℤ ℚ v), map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, congrFun (h.mark_repr hv) i, ← algebraMap_smul ℂ (S.P.ηQ i)]
  simp [Probe.ηC, Probe.ηQ]

open PowerSeries in
omit [StiffGeometry] in
lemma series_denom [MarkerDenom] (hf : S.Fortified p) (e : S.AffFrame) (i) :
    L.PSDenom (S.series e i) := by
  obtain ⟨s,⟨n,hn,h⟩,eq⟩ := MarkerDenom.series _ _ hf e i
  refine ⟨n,hn, fun j => ?_⟩
  rw [eq, coeff_rescale, mul_left_comm]
  exact ((isIntegral_natCast _).pow _).mul (h j)

variable [Geo.Comparison] [NcfFacts]

theorem cusp [ArchMarker] [MarkerDenom] (w : S.Weak p) (e : S.AffFrame) :
    S.P.IsCusp (S.affPeriods e) (S.series e) := by
  refine ⟨series_denom w.fortified e, 1, zero_lt_one, fun z _ γ hγ => ?_⟩
  obtain ⟨v,hb,hv⟩ := w.mark
  obtain ⟨c,hc,rel⟩ := ArchMarker.cusp _ e hb z γ hγ
  rw [affPeriods, S.mulVec S.first e (S.at_aff (z : ℂ)) (.mk γ) S.P.ηC c ?_]
  · exact hc
  rw [mark_sum w.toPrepared hv, ← S.coeff_walk]
  exact rel

variable [Cell.Frames.Existence] {I : Type*} {R : FrameRule ⊥ I}

lemma jump (h : R.Natural) (e : S.AffFrame) (σ : GalC) :
    S.universal.T (jumpGauge s₀ σ) = RH.jump (S.affPeriods e).along σ := by
  have d : S.Describes e (S.affPeriods e) := S.describes e
  have eq := h.jump .rat (.bot σ) d.here
  rw [d.here_b, RSys.jump, FrameRule.obj_P, d.here_period] at eq
  exact eq

theorem complete [ArchMarker] [MarkerDenom] [LogFam.DiskTheorem] (h : R.Natural)
    (w : S.Weak p) {τ} (ht : PeriodFactor τ) : Nonempty (S.Capsule τ) := by
  have hn : τ⁻¹ ^ S.r ≠ 0 := pow_ne_zero _ (inv_ne_zero ht.ne)
  obtain ⟨e,⟨g⟩⟩ := S.adapted w.toPrepared hn (fun e σ => by
    rw [← jump h e σ, ← inv_pow, map_pow, map_inv₀, ← mul_pow,
      ← mul_inv, ← ht.eq σ, inv_inv]
    exact ⟨_, w.stable _⟩)
  exact ⟨⟨e, _, S.describes e, ⟨g, w.valid, S.isPeriod w.toPrepared e, hn, cusp w e⟩⟩⟩

end Setup

open Cell

lemma existsPeriodFactor [Frames.Existence] {I : Type*} {R : FrameRule ⊥ I}
    (h : R.Natural) : ∃ τ, PeriodFactor τ :=
  let r := Frames.ofB (Gm.hbBasis (Sp.pt s₀) ℚ)
  ⟨_, periodFactor_of_reads (h.reads .rat r).dual⟩

theorem ArchReady.assemblyStep [Geo.Comparison] [NcfFacts]
    [ArchMarker] [MarkerDenom] [LogFam.DiskTheorem] [EmptyNatural] [Frames.Existence] :
    ArchReady where
  periodFactor := existsPeriodFactor (EmptyNatural.natural ⊥)
  get w := Setup.complete (EmptyNatural.natural ⊥) w

end OAI.NumberTheory.Transcendence.MumfordTate.M
