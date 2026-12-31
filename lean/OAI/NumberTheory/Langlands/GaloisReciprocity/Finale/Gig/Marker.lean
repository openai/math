module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Finale.Gig.Stage
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Narrow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.SlotsEmitterAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.StationConcert
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Marker
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Probe.ProbeBasic
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Boxes
import OAI.NumberTheory.Langlands.Base.Coherent

/-!
# The marker tower for the finite table pulse
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Finale.Gig
open ArithmeticIntersections Fwd Pose _root_.MeasureTheory Set
open scoped Ac InnerProductSpace Topology

variable (g : Gig)

def frame (B : Box g.t.L) : g.Frame :=
  ⟨B.relax g.le, B.band.len_le.trans_lt (by linarith [g.t.L_pos])⟩

def tape (w : ℝ) : SlotTape g.B.R g.t.L g.A where
  toSlotScalar := (g.T.narrow g.le).slotScalar w
  mark B := g.voice.image (g.dry (g.frame B) w)

variable {B C : Box g.t.L} {w u r : ℝ}

lemma mark (h : B.mass < w) (s) :
    ((g.tape w).mark B).cell s = g.dry (g.frame B) w (g.song.x.cell s) :=
  ((g.dry_image (B := g.frame B) h).cell s).trans (congrArg _ (g.voice_cell s))

lemma law (h : B.mass < w) : ((g.tape w).mark B).law = g.σ := by
  have univ : g.voice.measure univ = 1 := measure_univ (μ := g.σ)
  have law : g.voice.law = g.σ := by rw [PMeter.law, univ, inv_one, one_smul, σ]
  refine Eq.trans ?_ law
  apply PMeter.law_eq_of_smul B.mass_pos
  intro s _
  simp only [g.mark h, g.voice_cell, rk_bot, sub_zero]
  exact (g.dry_rk (B := g.frame B) h _).trans (mul_comm _ _)

lemma projects (p : Nat.Primes) (hu : 0 ≤ u) (h : u ≤ w) :
    (g.tape w).Projects (g.tape u) (g.T.radTG p u w) := by
  refine ⟨(g.tv.narrow g.le g.t.L_pos).slotScalar_projects p hu h, ?_⟩
  intro B hb s
  change B.mass < u at hb
  rw [g.mark (hb.trans_le h), g.mark hb]
  exact g.dry_rad p hu h _

variable (p : g.t.good)

def stereo (w r : ℝ) (B : Box g.t.L) (j : ℤ) :=
  (g.chord p j).image (g.wet p (g.frame B) w r)

lemma stereo_cell (h : B.mass < w) (j : ℤ) (s) :
    (g.stereo p w r B j).cell s = g.wet p (g.frame B) w r ((g.chord p j).cell s) :=
  (g.wet_image p (B := g.frame B) h g.meas _).cell _

lemma stereo_fst (h : B.mass < w) (j : ℤ) (s) :
    (g.stereo p w r B j).fst.cell s =
      g.wet p (g.frame B) w r (g.D.read p 0 (g.song.x.cell s)) := by
  rw [PMeter.cell_fst _ (g.ms s), g.stereo_cell p h, ← PMeter.cell_fst _ (g.ms s),
    g.chord_fst, g.speaker_cell]

lemma stereo_snd (h : B.mass < w) (j : ℤ) (s) :
    (g.stereo p w r B j).snd.cell s =
      g.wet p (g.frame B) w r (g.D.read p j (g.song.x.cell s)) := by
  rw [PMeter.cell_snd _ (g.ms s), g.stereo_cell p h, ← PMeter.cell_snd _ (g.ms s),
    g.chord_snd, g.speaker_cell]

lemma specializes (h : B.mass < w) (hr : 0 ≤ r) :
    ((g.tape w).mark B).Image (g.B.P.sp p 0 r (g.tape w).base) :=
  ⟨(g.stereo p w r B 0).fst, fun s => by
    rw [g.stereo_fst p h, g.mark h]
    exact (g.sp_dry p (B := g.frame B) h hr _).symm⟩

lemma markAt (h : B.mass < w) (hr : 0 ≤ r) (s) :
    ((g.tape w).markAt g.B.P p r B).cell s =
      g.wet p (g.frame B) w r (g.D.read p 0 (g.song.x.cell s)) := by
  refine ((g.specializes p h hr).cell s).trans ?_
  rw [g.mark h]
  exact g.sp_dry p (B := g.frame B) h hr _

lemma frame_lens {j : ℤ} (h : Lens p j B C r) :
    Lens p j (g.frame B).val (g.frame C).val r :=
  ⟨⟨h.band.1, h.band.2⟩, h.age, h.pos, h.le⟩

lemma stereo_fit {j : ℤ} (h : (g.tape w).Reads g.t.good p j B C r) :
    (g.stereo p w r B j).fst = (g.tape w).markAt g.B.P p r B ∧
    (g.stereo p w r B j).snd ≤ (g.tape w).markAt g.B.P p r C := by
  have hw : 0 ≤ w := (B.mass_pos.trans h.src).le
  constructor
  · apply PMeter.ext
    intro s _
    erw [g.stereo_fst p (w := w) h.src, g.markAt p (w := w) h.src h.pos.le]
  · apply PMeter.le_of_cell
    intro s _
    erw [g.stereo_snd p (w := w) h.src, g.markAt p (w := w) h.tgt h.pos.le]
    simpa using g.wet_lens p hw (g.frame_lens p h.toLens) j (g.song.x.cell s)

lemma lens {j : ℤ} (h : (g.tape w).Reads g.t.good p j B C r) :
    (g.tape w).lensPair g.B.P p r B C = g.stereo p w r B j :=
  PMeter.pair_unique (g.stereo_fit p h).1 (g.stereo_fit p h).2

lemma swap_le {j : ℤ} (h : (g.tape w).Reads g.t.good p j B C r) :
    (g.stereo p w r B j).map (fun z => (z.2,z.1)) (measurable_snd.prodMk measurable_fst) ≤
      g.stereo p w r C (-j) := by
  have bs : B.mass < w := h.src
  have ct : C.mass < w := h.tgt
  have hw := (B.mass_pos.trans bs).le
  rw [PMeter.prod_le_iff, PMeter.fst_map_pair, PMeter.snd_map_pair]
  change (g.stereo p w r B j).snd ≤ _ ∧ (g.stereo p w r B j).fst ≤ _
  constructor <;> apply PMeter.le_of_cell <;> intro s _
  · rw [g.stereo_snd p bs, g.stereo_fst p ct]
    simpa using g.wet_lens p hw (g.frame_lens p h.toLens) j (g.song.x.cell s)
  · rw [g.stereo_fst p bs, g.stereo_snd p ct]
    simpa using g.wet_lens p hw (g.frame_lens p h.toLens) 0 (g.song.x.cell s)
  · exact measurable_snd
  · exact measurable_fst

lemma note_zero {j : ℤ} (h : (g.tape w).Reads g.t.good p j B C r) (e : g.Eval p) :
    e.len (((g.tape w).lensPair g.B.P p r B C).cell {z | g.K z.1 z.2 ∉ g.notes p j}).obj = 0 := by
  have bs : B.mass < w := h.src
  apply g.wet_zero p (B := g.frame B) (w := w) e h.pos.le
  erw [g.lens p h, g.stereo_cell p bs, g.muted, g.wet_bot]
  exact bot_le

lemma plus_zero (h : (g.tape w).Reads g.t.good p 1 B C r) (e : g.Eval p) :
    e.len (((g.tape w).lensPair g.B.P p r B C).cell {z | g.K z.1 z.2 ≠ g.response p e}).obj = 0 := by
  have bs : B.mass < w := h.src
  apply g.wet_zero p (B := g.frame B) (w := w) e h.pos.le
  erw [g.lens p h, g.stereo_cell p bs]

lemma minus_zero (h : (g.tape w).Reads g.t.good p (-1) B C r) (e : g.Eval p) :
    e.len (((g.tape w).lensPair g.B.P p r B C).cell {z | g.K z.1 z.2 ≠ g.response p e}).obj = 0 := by
  have ct : C.mass < w := h.tgt
  let s := {z : g.A × g.A | g.K z.1 z.2 ≠ g.response p e}
  have le := PMeter.le_def.mp (g.swap_le p h) s
  have eq : (fun z : g.A × g.A => (z.2,z.1)) ⁻¹' s = s := by
    ext z
    change g.K z.2 z.1 ≠ _ ↔ g.K z.1 z.2 ≠ _
    rw [g.K_symm]
  rw [neg_neg, PMeter.cell_map _ (g.meas s), eq, g.stereo_cell p ct] at le
  apply g.wet_zero p (B := g.frame C) (w := w) e h.pos.le
  rw [g.lens p h]
  exact le

section
variable [ETape.SlotRichAPI]

lemma tape_valid (hw : 0 < w) : (g.tape w).Valid g.B.P g.t.good g.σ where
  toRich := ETape.SlotRichAPI.rich (g.tv.narrow g.le g.t.L_pos) hw g.t.good
  prob := by infer_instance
  carrier {B} h := by
    change B.mass < w at h
    rw [PMeter.carrier, g.mark h, Table.Label.cell_univ]
    exact g.dry_top
  law := g.law
  mark_mono {B C} h hc := by
    apply PMeter.le_of_cell
    intro s _
    change C.mass < w at hc
    rw [g.mark hc, g.mark ((mass_mono h).trans_lt hc)]
    exact g.dry_mono hw.le ⟨⟨h.1.1,h.1.2⟩,h.2⟩ _
  specializes hp h r := g.specializes ⟨_,hp⟩ h r.le
  fits h := ⟨_, g.stereo_fit ⟨_,h.mem⟩ h⟩

lemma tower : SlotTower g.B.P g.t.good (fun n => g.tape (n+1)) g.σ where
  valid n := g.tape_valid (by positivity)
  width _ := rfl
  mult _ := g.one
  projects h := ⟨_, g.projects ⟨2,Nat.prime_two⟩ (by positivity) (by exact_mod_cast Nat.add_le_add_right h.le _)⟩

/-- Final analytic requirements: horizon and a thin probe supporting efficient
approximations of the marker cells. -/
def Tuned : Prop :=
  Horizon g.t.good ∧ ∃ q : Probe g.t.L, q.innerU = g.song.probe ∧ q.Valid ∧
    ∀ n : ℕ, (g.tape (n+1)).Cheap g.σ q

end

/-! ## Cheapness and final discharge -/

abbrev melody (s) := (g.glyph (g.song.x.cell s)).narrow g.le

lemma tone (s) : Tone g.t _ (g.melody s) (g.σ.real s) := by
  rw [g.σ_real]
  apply Tone.narrow
  exact ⟨g.pure _, g.one ▸ g.cheap _, fun _ _ => g.spot_rk ..⟩

lemma offer {D : g.t.Frame g.t.L} {s ε c} (h : D.val.mass < w)
    (o : Tone.Offer (g.melody s) D w ε c) :
    (g.tape w).Offer D s ε c := by
  obtain ⟨y,hy,d,c⟩ := o
  refine ⟨y,hy,?_,c⟩
  erw [g.mark h, ← RankMetric.dist_eq_rdist]
  exact d

open Filter

lemma uniformCheap [ConcertAPI] (hw : 0 < w) {q : Probe g.t.L} (v : Swift g.t q) :
    (g.tape w).UniformCheap g.σ q := by
  have m := ConcertAPI.tariff (g.tv.narrow g.le g.t.L_pos) (t := g.t) le_rfl hw
  constructor
  · intro B _ hb
    obtain ⟨M,hM⟩ := m.scalar B hb.le
    exact ⟨M, fun n => hM n⟩
  · intro B s _ hb _ ε he
    obtain ⟨M,hM⟩ := m.marker (g.tone s) B B.band.len_le hb.le ε he
    refine ⟨M, fun n => g.offer ?_ (hM n)⟩
    change (B.shift n).mass < w
    rwa [mass_shift]
  · intro s _ ε he
    filter_upwards [m.efficient v (g.tone s) ε he, v.ref_mass.eventually (gt_mem_nhds hw)]
      with k hi h
    intro n
    have rank : (g.tape w).base.rank = w := by
      change (g.T.T w).rank = _
      rw [g.tv.rank hw.le, g.one, one_mul]
    rw [SlotTape.Efficient, rank]
    apply g.offer _ (hi n)
    change (q.high (k,n)).mass < w
    rwa [q.mass_eq]

lemma tuned [ConcertAPI] [PNT.PrimeTheorem] : g.Tuned := by
  obtain ⟨q,eq,v⟩ := ConcertAPI.exists_probe g.t le_rfl g.song.probe g.song.large
  exact ⟨g.t.horizon,q,eq,v.toValid,
    fun _ => (g.uniformCheap (by positivity) v).cheap v.toValid⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Finale.Gig
