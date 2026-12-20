/- Changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Pen
public import OAI.NumberTheory.RankCircuits.Spectral.Fee.Exposure
public import OAI.NumberTheory.RankCircuits.Hearth.Mean

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open Square NSA Growth Igneous Tally
set_option synthInstance.maxSize 4096

namespace Archive

open Arena Dynamo Harp
variable (z : Archive) [z.Ukulele]

open ScaleSeq Hearth

/-- Base rate budget. -/
@[trop_unfold] abbrev registerScale := QS 1000

variable {r : Row} {t : ℝˢ} {f : Fuel}

/-- Charge content for a paid row. -/
structure PaysRow (r : Row) (t : ℝˢ) (L : Loss z.Z) : Prop where
  clock : |t| ≤ clockCap
  exposed : Loss.Exposed registerScale z.sounds (z.harp.dense (bank z.E r t)) L
  pad : ∃ c, topS.res ((Q 1090)⁻¹) ≤ c ∧ Loss.Part z.sounds (c • z.penLoss r) L

theorem PaysRow.pen {z : Archive} [z.Ukulele] {L} (h : z.PaysRow r t L) (w) {F : Pin → z.Z.Pt}
    (box : ∀ p, (F p).box rail) :
    z.penLoss r (L.prox w F) = 0 := by
  obtain ⟨_,lg,p⟩ := h.pad
  exact z.pen_enforce p lg w box

-- Exposure combinators at dense scores
variable {s u v : Score z.E}

theorem exposes_left (s t) : Loss.Exposed registerScale z.sounds
    (z.harp.dense s) (z.harp.dense (s+t)) := by
  rw [Instrument.dense,Instrument.band_add]
  exact ((z.mute_dense s).inl (z.mute_dense t)).exposed

theorem exposes_right (s t) : Loss.Exposed registerScale z.sounds
    (z.harp.dense t) (z.harp.dense (s+t)) := by
  rw [Instrument.dense,Instrument.band_add]
  exact ((z.mute_dense s).inr (z.mute_dense t)).exposed

theorem exposes_scale (f) {c m} (fat : Loss.Fat registerScale (topS.res c)) :
    Loss.Exposed registerScale z.sounds (z.harp.dense f) (z.harp.dense (Score.scale c f m)) := by
  rw [Instrument.dense,Instrument.band_scale]
  exact (z.mute_dense f).into_scale fat

theorem j_exposes (r t) : Loss.Exposed registerScale z.sounds
    (z.harp.dense (bank z.E r t)) (z.harp.dense (j z.E r t)) := by
  unfold j
  refine Loss.Exposed.trans ?_ (z.exposes_scale _ (by rtrop))
  refine Loss.Exposed.trans ?_ (z.exposes_left _ _)
  exact z.exposes_scale _ (by rtrop)

theorem ign_exposes (r t) : Loss.Exposed registerScale z.sounds
    (z.harp.dense (bank z.E r t)) (z.harp.dense (ign z.E r t)) :=
  (z.j_exposes _ _).trans (z.exposes_left _ _)

theorem proxy_exposes (r t) : Loss.Exposed registerScale z.sounds
    (z.harp.dense (bank z.E r t)) (z.harp.dense (proxy z.E r t)) := by
  unfold proxy
  refine Loss.Exposed.trans ?_ (z.exposes_left _ _)
  exact z.exposes_scale _ (by rtrop)

theorem flash_exposes (r t i) : Loss.Exposed registerScale z.sounds
    (z.harp.dense (bank z.E r t)) (z.harp.dense (flash z.E r t i)) := by
  unfold flash
  refine Loss.Exposed.trans ?_ (z.exposes_left _ _)
  refine Loss.Exposed.trans ?_ (z.exposes_right _ _)
  exact (z.j_exposes _ _).trans (z.exposes_scale _ (by rtrop))

theorem total_part (s : Row → ℝˢ → Score z.E) (h : f.Has r t) :
    Loss.Part z.sounds (z.harp.dense (s r t)) (z.harp.dense (f.total s)) := by
  cases f using Fuel.cases
  · rw [Fuel.has_one] at h; rcases h with ⟨rfl,rfl⟩
    rw [Fuel.total_one]; exact (z.mute_dense _).refl
  rw [Fuel.total_pair,Instrument.dense,Instrument.band_add]
  rw [Fuel.has_pair] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (z.mute_dense _).inl (z.mute_dense _)
  · exact (z.mute_dense _).inr (z.mute_dense _)

theorem paysRow_mock (ok : f.OK) (h : f.Has r t) :
    z.PaysRow r t (z.harp.dense (f.mock z.E)) := by
  have p := z.total_part (proxy z.E) h
  refine ⟨ok.cap h,(z.proxy_exposes _ _).trans p.exposed,1,by rtrop,?_⟩
  rw [Loss.scale_id]; exact (z.part_proxy _ _).trans p

theorem paysRow {d : Tag} (ok : d.OK) (h : d.Has r t) :
    z.PaysRow r t (z.harp.cost d) := by
  have clk := ok.cap h
  cases d using Tag.cases with
  | idle => simp at h
  | burn f c =>
    rw [Tag.ok_burn] at ok
    rw [Tag.has_burn] at h
    rw [z.harp.cost_burn f ok.2]
    have p : Loss.Part z.sounds (z.harp.dense (ign z.E r t)) (z.harp.fire f) :=
      z.total_part _ h
    have b := ok.2
    unfold BurnOK at b
    exact ⟨clk, ((z.ign_exposes _ _).trans p.exposed).scale_right (by rtrop),
      _,by rtrop,((z.part_ign _ _).trans p).smul (topS.res c)⟩
  | pulse s a i =>
    rw [Tag.has_pulse] at h
    rcases h with ⟨rfl,rfl⟩
    rw [z.harp.cost_pulse]
    exact ⟨clk, (z.flash_exposes _ _ _).scale_right (by rtrop),topS.res pulseTime,
      by rtrop,(z.part_flash ..).smul _⟩

theorem penalty_zero {X : z.Z.Pt}
    (h : ∀ r t, f.Has r t → z.penLoss r X = 0) :
    z.harp.penalty f X = 0 := by
  cases f using Fuel.cases with
  | one r t =>
    rw [Instrument.penalty_one]
    exact h r t (by simp)
  | pair r t s u =>
    rw [Instrument.penalty_pair,Loss.add_apply]
    change z.penLoss r X + z.penLoss s X = 0
    rw [h r t (by simp),h s u (by simp),zero_add]

theorem mute_cost (d) : Loss.Mute z.sounds (z.harp.cost d) := z.mute_dense _

theorem cost_cross (d d') (w : Weights) (X) :
    z.harp.cost d ((z.harp.cost d').prox w X) ≤ w.E (fun p => z.harp.cost d (X p)) :=
  z.mutual_prox (z.mute_cost d) (z.mute_cost d') w X

end Archive
end OAI.NumberTheory.RankCircuits
