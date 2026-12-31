module

public import OAI.NumberTheory.Langlands.LatticeModifications.Radio.RadioToken
public import OAI.NumberTheory.Langlands.LatticeModifications.Speaker.Speaker
import OAI.NumberTheory.Langlands.LatticeModifications.Radio.RadioFlash
import OAI.NumberTheory.Langlands.LatticeModifications.Speaker.JitterProof

/-! # Playback and price for radios -/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open Supply Rates Compression EN _root_.Filter
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
namespace Radio

variable {S : FieldSetup F} {B : Backdrop} {W : WireSys B.N} [W.Complete] [W.Independent]
  {f : Face} (r : Radio S B W f)

variable [GenericKit.{0}] [VelocityKit.{0}] [BT.AptAPI.{0}]
  {o : Outpost B} {l : S.Scope o.p} {y : ℕ → S.QuakeShape}
  {x : Mission W o l y} {c : x.Seat f} {N : ℝ} {r} {H : Geo finiteKit} {t : Tuner}

variable [ThermalAPI] [ThermalNaturalAPI]
open Speaker

namespace Live
variable {m : Micro} (h : r.Live x c N) (quiet : QuietFrom N) (cal : o.Calibrated t H)
  {b : Badge}

include h quiet cal

lemma sync_voltage (hb : b.col ∈ f)
    (air : o.vox.OnAir S.chassis b.chip m) (zoom : N ≤ m.M) (j : m.Leaf) (off) (hs) :
    ∃ p, x.Sync (r.voltage t H off b hb m j) p ∧
    ∀ᶠ i in x.U.f,
      let songs := ((c i).pose off).songs (x.terrain i).sched b hs m j
      songs.Clear → (p i).Flutter (o.vox.signal b.chip songs) (1 / m.peak ^ 6) := by
  have he : o.tuner = t := cal.tuner
  subst t
  let w := S.chassis.rate b.chip m j
  choose q hq fl using fun a => h.sing zoom (b := S.chassis.summand m j a) (air.ripe j a) (w a)
    (Trigger.row off b hb m j a)
  refine ⟨_, B.rep.matched_siren _ _ _ _ _ _ h.valid hq
    (fun a => h.hum _ _ _) (h.anchor _ _), ?_⟩
  filter_upwards [eventually_all.mpr fl] with i hi songs clear
  change _root_.OAI.NumberTheory.Langlands.Score.Flutter _ (o.vocal.pennant
    ((o.choir.vibe o.tuner songs).voltage b.chip)).toScore _
  rw [cal.vocal.pennant_voltage]
  have pilot : (o.choir.vibe o.tuner songs).pilot b.chip =
      S.chassis.knob o.tuner H b.chip m j := air.knob cal.same cal.choir clear
  have mass (A) : o.sys.mass (B.rep.wire A) = 1 :=
    (WireSys.mass_ofCategory _ _).trans (cal.vocal.length A)
  rw [pilot]
  refine (B.rep.flutter_siren _ _ _ _ _ _ mass (ε := fun a => m.buzz * w a) ?_).mono ?_
  · intro a
    specialize hi a
    rw [Trigger.path_row] at hi
    exact hi (clear a)
  · have taut := air.taut clear
    refine (taut.buzz ?_).trans ?_
    · intro a
      exact (one_le_pow₀ m.lg_gt.le).trans (air.var songs a (clear a).1 (clear a).2).1
    apply (le_div_iff₀ (pow_pos m.peak_pos _)).mpr
    rw [mul_assoc, ← pow_add]
    exact (quiet _ zoom).soft

lemma soft_ticket (b : Badge) (m : Micro) (off) :
    ∃ q, x.Receives (r.ticket t H off b m) q ∧
    ∀ᶠ i in x.U.f, b.col ∈ f → N ≤ m.M → o.vox.OnAir S.chassis b.chip m → ∀ hs,
      let songs := ((c i).pose off).songs (x.terrain i).sched b hs m
      (∀ j, (songs j).Clear) → SoftChip o b m songs (q i) := by
  by_cases hm : b.col ∈ f ∧ N ≤ m.M ∧ o.vox.OnAir S.chassis b.chip m
  swap
  · exact ⟨_, h.valid.lift_rel _, .of_forall fun _ hb hz ha => (hm ⟨hb, hz, ha⟩).elim⟩
  obtain ⟨hb, hm⟩ := hm
  choose p sync fl using fun j => h.sync_voltage quiet cal hb hm.2 hm.1 j off
    (Finset.mem_image_of_mem Prod.fst hb)
  rw [ticket, dite_eq_left hb]
  refine ⟨_, h.valid.crate _ (fun j _ => (sync j).ge _), ?_⟩
  filter_upwards [eventually_all.mpr fl] with i hi _ _ _ hs songs clear
  exact ⟨_, rfl, fun j => ⟨(p j i).toScore, hi j (clear j), le_rfl, .inl rfl⟩⟩

lemma price {D} (hn : N ≤ D) {ε : ℝ} (he : 0 < ε) {A : Badges}
    (sub : A.face ⊆ f) (z off) :
    let w := A.withZoom z
    ∀ᶠ i in x.U.f, Audible (o := o) D (ε / 2) (x.terrain i) A z ((c i).pose off) →
      rdist (x.lift (r.token t H w off) i)
        (o.vox.rect (x.terrain i) w ((c i).pose off)) ≤ ε * w.mass := by
  intro w
  choose p hp fl using fun b m => h.soft_ticket quiet cal b m off
  let q (i : x.I) (a : Badge × ℕ) : o.vox.cuts
      (S.chassis.brocade B.rates Badge.chip (fun i => zoomMicro i.2) ⊤ a) :=
    p a.1 (zoomMicro a.2) i
  have sync : x.Shadow (r.token t H w off) (fun i => o.vox.weave.tuck (q i) w) :=
    h.valid.crate _ (fun _ _ => hp _ _)
  have d := h.valid.tendsto_dist (h.valid.lift_rel (r.token t H w off)) sync
  rw [dist_self] at d
  have col (b) (hb : b ∈ A) := sub (Finset.mem_image_of_mem Badge.col hb)
  have slots : A.slots ⊆ f.slots := by
    intro s hs
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hs
    exact Finset.mem_image_of_mem Prod.fst (col _ hb)
  filter_upwards [d.eventually (gt_mem_nhds (mul_pos (half_pos he) w.mass_pos)),
    eventually_all.mpr (fun b : A => fl b (zoomMicro (z b)))] with i near hi ha
  refine (rdist_triangle _ (o.vox.weave.tuck (q i) w) _).trans ?_
  rw [← add_halves ε, add_mul]
  refine add_le_add (le_of_lt near) ?_
  rw [rdist_comm]
  apply ha.price (fun _ hz => quiet _ (hn.trans hz)) cal.vocal slots (q i)
  intro b hb hs
  obtain ⟨hz, air, clear⟩ := ha.2 b hb
  exact hi ⟨b,hb⟩ (col b hb) (hn.trans hz) air hs (clear hs)

end Live

public theorem speaker (r : Radio S B W f) {serve : Outpost B → Prop} {D : ℝ}
    (s : ArchFlash.Sponsor S t serve N D)
    (quiet : QuietFrom N) (H : Geo finiteKit) :
    ∃ sp : Speaker S B W f t,
    sp.token = r.token t H ∧
    ∀ {o}, serve o → o.Calibrated t H →
      ∀ {l : S.Scope o.p} {y} {x : Mission W o l y} {c}, Amplifies o l y →
        r.Live x c N → sp.Plays x c (max N D) := by
  obtain ⟨ψ, hψ⟩ := s.broadcast (r.flash H)
  refine ⟨⟨ψ, r.token t H⟩, rfl, ?_⟩
  intro o serve cal l y x c amp live
  exact {
    screen := (hψ serve (live.plays_flash quiet cal)).mono (le_max_right ..)
    amp := amp
    price := fun _ he _ sub => live.price quiet cal (le_max_left ..) he sub }

end OAI.NumberTheory.Langlands.LatticeModifications.Radio
