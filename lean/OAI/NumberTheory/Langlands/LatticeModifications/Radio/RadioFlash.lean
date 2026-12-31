module

public import OAI.NumberTheory.Langlands.LatticeModifications.TerrainRadio
import OAI.NumberTheory.Langlands.Union

/-!
# Detector banks for a radio

Each ray of each net gets a flag by weaving letters; the bank sums
their threshold cuts on the neutral wire. In use, the PP (junction)
specialization of the sum should not be confused with arbitrary
specialization of the data for the flags individually.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open Supply Rates Compression EN _root_.Filter
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
namespace Radio

variable {S : FieldSetup F} {B : Backdrop} {W : WireSys B.N} [W.Complete] [W.Independent]
  {f : Face} (r : Radio S B W f)
  {R : Reel S.clock} (b : Band S.chassis R)

def beam (k : ℝ) (g : R.Groups) (i : g.Color) (n : NetCmd S f R) (u : n.Idx) :
    B.Color W (b.bank B.rates g (some i)) :=
  (B.rep.flags W).weave (b.letters B.rates g _) fun j =>
    r.sing b.zoom k _ (R.summand j.val.1) (b.msg _) (n.trig u j.val)

def cost (H : Geo finiteKit) (m : Micro) (g : R.Groups) (i : g.Color) : ℝ :=
  ∑ j : g.Part (some i), R.wt m j.val.1 * (b.msg j).disp H 1

public def flash (H : Geo finiteKit) : ArchFlash S B W f where
  bank b m cap k g i n :=
    Finset.univ.sup fun u => sensorCut cap (cost b H m g i) (n.loss u) (r.beam b k g i n u)

variable [GenericKit.{0}] [VelocityKit.{0}] [BT.AptAPI.{0}]
  {o : Outpost B} {l : S.Scope o.p} {y : ℕ → S.QuakeShape}
  {x : Mission W o l y} {c : x.Seat f} {N : ℝ} {r} {H : Geo finiteKit} {t : Tuner}

lemma Live.beam {b : Band S.chassis R} (h : r.Live x c N) (quiet : QuietFrom N)
    (cal : o.Calibrated t H) {m : Micro} {k cap : ℝ}
    (zoom : N ≤ b.zoom.M) (ok : b.BuzzOK m cap k)
    (g : R.Groups) (i : g.Color) (n : NetCmd S f R) (u : n.Idx) :
    ∃ p, x.Sync (r.beam b k g i n u) p ∧
    ∀ᶠ j in x.U.f, n.Hot g i (c j) k →
      (p j).Flutter (o.sound ((n.net b o.choir g i (c j)).ray u)) (1/cap^50 / workerClock m) := by
  choose q sync fl using fun j : g.Part (some i) =>
    h.sing zoom (b := R.summand j.val.1) (ok.ripe j.val) (R.rate j.val.1) (n.trig u j.val)
  let d := b.letters B.rates g (some i)
  refine ⟨fun j => (B.rep.flags _).weave d (fun v => q v j),
    B.rep.matched_flags_weave h.valid d sync, ?_⟩
  filter_upwards [eventually_all.mpr fl] with j hj hot
  dsimp only [Outpost.sound, NetCmd.net, Band.echo]
  rw [cal.vocal.pennant_pi]
  exact (B.rep.flutter_flags_weave d fun v => hj v (hot u v)).mono
    (ok.error (quiet _ zoom).loud g _)

public theorem Live.plays_flash (h : r.Live x c N) (quiet : QuietFrom N) (cal : o.Calibrated t H) :
    (r.flash H).Plays x c N where
  valid := h.valid
  specializes := by
    intro R b m cap k zoom ok g i n
    have e : cost b H m g i = b.energy o.choir m g (some i) :=
      Finset.sum_congr rfl fun v _ => congrArg (_ * ·) (cal.same.disp (b.msg v.val))
    choose p hp fl using h.beam quiet cal zoom ok g i n
    refine ⟨fun j => Finset.univ.sup fun u => sensorCut cap (cost b H m g i) (n.loss u) (p u j),
      h.valid.sumPost _ (fun u => (hp u).ge _), ?_⟩
    filter_upwards [eventually_all.mpr fl] with j hj hot
    rw [e]
    refine ⟨fun u => p u j, fun u => hj u hot, ?_, ?_⟩
    · intro u
      refine le_trans ?_ (Finset.le_sup (Finset.mem_univ (show n.Idx from u)))
      exact le_rfl
    rw [Finset.sup_univ_eq_iSup]
    exact rk_iSup_le_sum _

end OAI.NumberTheory.Langlands.LatticeModifications.Radio
