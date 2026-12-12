module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.OrientationStability
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FrameAction
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.TinyScalars
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.ErrorBounds

/-!
# Exponential errors, by layer

Proof of OrientationPerturbation. Reuse Cut with error matrices. Compare prior
as e.g. noise in Firefly and freezing the dormant flag in Finale.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.Station

open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Filter Matrix LimitStates
open scoped Alphabet

open FullBand

variable [Digit] [Stove] {Ω I : Type} {B : Batch Ω} [B.VanishingBatch] {t : Therm} {S : Station B t}
  {P : PairGauge} {σ : ℕ → ℝ}
  [Fintype I] [DecidableEq I]

namespace Ready

variable (h : S.Ready P σ)
include h

lemma pin_veil [StateSpace.DialLaw] {b} (hb : S.Calm b) {T} (ht : Pitch S.K b T)
    {z} (nz : z ≠ 0) (hz : T.Low z) :
    pin z (S.veil I b) ≤ S.bottom I := by
  obtain ⟨m,m0,y,hy,rfl⟩ := hz.factor_shade
  have ny := left_ne_zero_of_mul nz
  rw [pin_mul ny (shade_ne T m), pin_shade]
  apply le_trans _ (pin_le h.trace h.bottom_in.mx ny
    (hy.stepDn (ht.over_log hb.pos)).toLow.toSub)
  apply (pin y).monotone
  rw [← h.hood_knob hb ⟨T, ht, m, m0, rfl⟩, hood, dial_inf, dial_dial, neg_add_cancel, dial_zero]
  exact inf_le_left

variable {ξ : Splits} {r : Fin 3} {C : ℝ} (s : Side) {F G : Tape (UltraGerm B.U ℂ) I}

/-- One-sided error test. Adapted from Cut. -/
lemma hover_layer (hf : Fits S.N F) (hg : Fits S.N G)
    (w : ApproximateFlagImage S.K ξ C r F G 1)
    (layer : ComplexBand B t I) (one : ComplexBand B t Unit)
    (many : layer = cfamily (fun _ => one))
    (fixed : ∀ {g}, Clear S.K g → actByGerm g layer = layer)
    (off : ∀ {z}, z ≠ 0 → Haze S.K ξ C r z → pin z one ≤ S.bottom Unit) :
    S.face s F ⊓ layer ≤ S.face s G := by
  obtain ⟨d,A,a,c⟩ := hf.clear S.K
  obtain ⟨e,D,b,q⟩ := hg.clear S.K
  have hd := a.fits_iff.mp hf
  have he := b.fits_iff.mp hg
  rw [h.read s hf a c, h.read s hg b q, ← fixed c, ← (actByGerm A).map_inf,
    ← (actByGerm D⁻¹).le_iff_le, jackL q.unit, ← jack_mul q.inv.unit c.unit, many,
    rim, rim, ← cfamily_inf]
  have w' := b.back.mul_hover (w.mul_maps a.maps c.small.toMild) q.rev.toMild
  rw [Matrix.one_mul] at w'
  refine jack_cfamily_le (q.inv.unit.mul c.unit) fun j i nz => ?_
  rcases le_or_gt (d i) (e j) with le | lt
  · have mx := h.node_mx (side_in s (hd i) base_mem)
    exact ((pin _).monotone inf_le_left).trans
      ((pin_le h.trace mx nz (q.rev.mul c.small j i)).trans (h.edge_le s (hd i) (he j) le))
  · apply le_trans (((pin _).monotone inf_le_right).trans (off nz (w'.std lt)))
    rw [bottom, const_unit]
    have le := h.edge_le s base_mem (he j) (he j).1
    cases s <;> exact le

lemma hover_veil [StateSpace.DialLaw] (hf : Fits S.N F) (hg : Fits S.N G) (ha : S.Calm ξ.a)
    (w : ApproximateFlagImage S.K ξ C 2 F G 1) :
    S.face s F ⊓ S.veil I ξ.a ≤ S.face s G := by
  refine h.hover_layer s hf hg w _ _ (S.veil_many _) (fun c => h.jack_veil c _) ?_
  intro z nz haz
  obtain ⟨T,ht,hz⟩ := haz.mist
  exact h.pin_veil ha ht nz hz

end Ready

namespace Pitched
variable [Lens] [Direct] (h : S.Pitched P σ)
include h

lemma hover_face (s) {F G : Tape (UltraGerm B.U ℂ) I} (hf : Fits S.N F) (hg : Fits S.N G) {ξ}
    (w : ApproximateFlagImage S.K ξ (nonnegativeSpeed σ) 0 F G 1) : S.face s F ≤ S.face s G := by
  rw [← inf_eq_left.mpr (h.facets.axis s hf).1.hi]
  refine h.hover_layer s hf hg w _ _ rfl (fun c => h.jack_top c) ?_
  intro z nz haz
  obtain ⟨D,lt,hz⟩ := haz
  rw [bottom, const_unit]
  exact h.pin_off summit_in base_in nz lt hz

lemma fog [StateSpace.DialLaw] : S.TiltedLaw I (nonnegativeSpeed σ) where
  whole s _ _ hf hg _ := h.hover_face s hf hg
  dormant s _ _ hf hg _ := h.hover_veil s hf hg

end Pitched

omit [Digit] in
theorem OrientationPerturbation.of_prerequisites [Lens] [Direct] [StateSpace.DialLaw] : OrientationPerturbation where
  toFacts := inferInstance
  fog h _ _ _ := h.fog

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.Station
