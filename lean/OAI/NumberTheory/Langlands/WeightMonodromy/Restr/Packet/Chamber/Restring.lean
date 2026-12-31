module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Chamber.Angles
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Chamber.Petals
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Chord
import OAI.NumberTheory.Langlands.Score2.ScoreBT
import OAI.NumberTheory.Langlands.RankedMoments
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.IsRamp.RampLaw
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.PrismScore

/-!
# Transferring through chords

Ramp pairs with certificates throughout nonnegative price, then bends.
Transfers for the Clean test and the full-width overlap test.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Chamber

open Real Set

variable {L L' : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice L'] [Ranked L'] [CutOK L']

omit [Ranked L] [CutOK L] in
private lemma nonneg_shift {f : Score L} (hf : 0 ≤ f) {a} (ha : 0 ≤ a) :
    0 ≤ f.addConst a := by
  apply hf.trans
  rw [Score.le_def]
  intro t
  rw [Score.ge_addConst]
  exact f.ge_antitone (sub_le_self _ ha)

private lemma mean_shift {f : Score L} (hf : f.Bounded) (a) :
    (f.addConst a).mean = f.mean + rk (⊤ : L) * a :=
  Score2.mean_addConst ⟨f, hf.l2⟩ a

variable {X Y : Type}
    [Lattice X] [Ranked X] [BT X] [MetricSpace X] {o : X}
    [Lattice Y] [Ranked Y] [BT Y] [MetricSpace Y] {o' : Y}

section
variable {R : Prism L o} {S : Prism L' o'} (χ : Chord R S)

private lemma sync_shift {f f'} (hf : Sync χ.cert f f') {a} (ha : 0 ≤ a) :
    Sync χ.cert (f.addConst a) (f'.addConst a) := by
  refine ⟨χ.addConst hf.pair ha, nonneg_shift hf.nonneg ha, nonneg_shift hf.nonneg' ha,
    hf.bounded.addConst _, hf.bounded'.addConst _, ?_⟩
  rw [mean_shift hf.bounded, mean_shift hf.bounded', hf.mean, χ.mass]

/-- A pair of ramps for transfer. -/
structure Bridges (p : ℝ → L) (p' : ℝ → L') (m : ℝ) : Prop where
  ramp : IsRamp p m
  ramp' : IsRamp p' m
  cert {T} : 0 ≤ T → χ.cert ((Score.ramp p).scale T) ((Score.ramp p').scale T)

variable {χ} {p q : ℝ → L} {p' q' : ℝ → L'} {m n T : ℝ}

lemma Bridges.sync (hp : Bridges χ p p' m) (hT : 0 ≤ T) :
    Sync χ.cert ((Score.ramp p).scale T) ((Score.ramp p').scale T) := by
  refine ⟨hp.cert hT, (Score.range_scale_ramp _ hT).1, (Score.range_scale_ramp _ hT).1,
    (Score.ramp_bounded _).scale _, (Score.ramp_bounded _).scale _, ?_⟩
  rw [Score.mean_scale _ hT, Score.mean_scale _ hT, hp.ramp.mean, hp.ramp'.mean]

lemma Bridges.eq (hp : Bridges χ p p' m) (hq : Bridges χ q q' n)
    (hT : 0 ≤ T) (he : R.needle p T = R.needle q T) :
    S.needle p' T = S.needle q' T :=
  χ.send_eq (hp.sync hT) (hq.sync hT) he

variable [RankCC X] [BTMetric X] [BT.Flat X] [RankCC Y] [BTMetric Y] [BT.Flat Y]

lemma Bridges.clean (hp : Bridges χ p p' m) (hq : Bridges χ q q' n)
    (h : Clean R (p 1) (q 1)) (hsep : p' 1 ⊓ q' 1 = ⊥) :
    Clean S (p' 1) (q' 1) := by
  have mix {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
      Sync χ.cert (mixed p q a b) (mixed p' q' a b) := by
    refine ⟨χ.sup (hp.cert ha) (hq.cert hb), mixed_nonneg _ _ ha _,
      mixed_nonneg _ _ ha _, mixed_bounded .., mixed_bounded .., ?_⟩
    rw [mixed_mean hp.ramp hq.ramp h.direct ha hb,
      mixed_mean hp.ramp' hq.ramp' hsep ha hb]
  apply clean_of_affine S hp.ramp' hq.ramp' hsep
  intro a b c d ha hb hc hd
  exact χ.send_interp (mix ha hb) (mix hc hd) (mix (by positivity) (by positivity)) _
    (affine_of_clean R hp.ramp hq.ramp h ha hb hc hd)

end

variable {G : Type} [Finite G] [RankCC X] [RankCC Y]
    {R : Imprint G L o} {S : Imprint G L' o'} {P : PhaseData G} {B : ℝ}
    (r : R.Good P B) (s : S.Good P B)
    (χ : Chord R.prism S.prism)
    (cert : ∀ {x}, Fits P B x → ∀ {t}, 0 ≤ t → χ.cert (R.cue x t) (S.cue x t))
    {x y : StepProfile G} {p q M : ℝ}
include r s cert

private lemma sync_curve (hx : Fits P B x) (hp : 0 ≤ p) (hM : 0 ≤ M) :
    Sync χ.cert (R.curve x p M) (S.curve x p M) := by
  refine ⟨χ.lub ?_ (r.lub_curve hp hM hx) (s.lub_curve hp hM hx),
    r.curve_nonneg hp hM hx, s.curve_nonneg hp hM hx,
    r.curve_bounded hp hM hx, s.curve_bounded hp hM hx,
    (r.mean_curve hp hM hx).trans (s.mean_curve hp hM hx).symm⟩
  exact fun t => cert (hx.mono (tail_le _ t)) (rate_nonneg hp hM t)

variable [BTMetric X] [BT.Flat X] [BTMetric Y] [BT.Flat Y]

/-- Overlap transfer in the narrow case (both profiles fill the chamber). -/
theorem transfer_overlap (hx : Fits P B x) (hy : Fits P B y)
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (fx : x.mass = rk (⊤ : L)) (fy : y.mass = rk (⊤ : L))
    (he : R.bend x p 0 = R.bend y q 0)
    (ho : (R.wing x p).Overlap (R.wing y q) o (p * x.cost)) :
    (S.wing x p).Overlap (S.wing y q) o' (p * x.cost) := by
  have cx {M} := sync_curve (M := M) r s χ cert hx hp
  have cy {M} := sync_curve (M := M) r s χ cert hy hq
  have he' : S.bend x p 0 = S.bend y q 0 := χ.send_eq (cx le_rfl) (cy le_rfl) he
  have hk : p * x.cost = q * y.cost := by
    have a := r.area_bend hp le_rfl hx
    rw [he] at a
    linarith only [a, r.area_bend hq le_rfl hy]
  have ry := r.ready hq hy (fy.trans R.prism.mass.symm)
  have sy := s.ready hq hy ((fy.trans χ.mass).trans S.prism.mass.symm)
  rw [← he, ← hk] at ry
  rw [← he', ← hk] at sy
  apply (s.ready hp hx ((fx.trans χ.mass).trans S.prism.mass.symm)).overlap sy
  intro M hM
  rw [← ((s.sends hp le_rfl hx).addConst (M/2)).send_eq]
  apply χ.send_interp (cx hM.le) (cy hM.le) (sync_shift χ (cx le_rfl) (by positivity))
  rw [((r.sends hp le_rfl hx).addConst (M/2)).send_eq]
  exact (r.ready hp hx (fx.trans R.prism.mass.symm)).springs ry ho M hM

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Chamber
