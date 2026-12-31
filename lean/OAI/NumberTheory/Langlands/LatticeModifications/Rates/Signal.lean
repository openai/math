module

public import OAI.NumberTheory.Langlands.LatticeModifications.BandContact
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Combat
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.NegativeTest
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Armed
import OAI.NumberTheory.Langlands.LatticeModifications.TrajBasic

/-!
# Detector readiness across a band
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open FieldSetup Scope Quake MGL Compression EN Real Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

structure Band.Signal {R : Reel S.clock} (b : Band S.chassis R)
    (D L k₀ : ℝ) (r : R.Slot → ℝ) : Prop where
  resonant : Resonant b.zoom
  ready (j) : ClearTone b.zoom L (max k₀ D) (r j) (b.msg j)

/-- Eventual availability of clear tones. -/
structure Sound (S : FieldSetup F) (t : Tuner) (L : ℝ) : Prop where
  pos : 0 < L
  raw (k₀) : ∀ᶠ m in comap Micro.M atTop,
    ∀ {w : Stock m} {R : Reel S.clock} (k : Hire w R),
      (k.raw t S.chassis).Signal m.coarse L k₀ (fun j => m.rowScale (k.finer j))
  ink (k₀) : ∀ᶠ s in atTop, ∀ {K : LabelKit} {A : RateAtlas K}
    (f : Setup A t S.chassis s), (∀ j, f.level j ≤ s^(0.25:ℝ)) →
      f.band.Signal (body s) L k₀ (fun j => Ink.resolution s (f.level j))

variable {p : Nat.Primes} {l : S.Scope p}
variable {K : LabelKit} {G : Geo K} {A : RateAtlas K} {Q : Choir A G p}
variable {R : Reel S.clock}

namespace Band

variable {b : Band S.chassis R} {D L k₀ : ℝ} {r : R.Slot → ℝ}

def variance (b : Band S.chassis R) (_Q : Choir A G p) (j : R.Slot) : ℝ :=
  (b.msg j).disp (G.pull (A 1)) 1

lemma weight (m) (j : R.Slot) :
    workerClock m * R.rate j.1 = R.wt m j.1 := by
  unfold workerClock Reel.wt
  ring

lemma Signal.note_combat {a : Arena l} {B : ℝ}
    (h : b.Signal D L k₀ r) (ha : a.Armed B L k₀ b.zoom) (m) (hq : Q.Valid)
    {q : l.Quake} {s : Bool} {t} (ht : Ordered p q.shape s t) (ht' : ‖t‖ ≤ B)
    (v u) (j : R.Slot) :
    Combat a (S.dial t v) (R.summand j.1) u
      (fun x : q.Site s ↦ b.note Q j (x.path (S.dial t v) (R.summand j.1) u)) (r j)
      (workerClock m) (R.wt m j.1) (R.wt m j.1 * b.variance Q j) := by
  rw [← weight m j]
  apply ha ht ht' v (R.summand j.1) u _ hq _ (workerClock_pos m)
  obtain ⟨h1,h2,h3,k,hk,h4⟩ := h.ready j
  exact ⟨h1,h2,h3,k,(le_max_left ..).trans hk,h4⟩

lemma negative {I : Type} (m) (g : R.Groups) (i : Option g.Color)
    (x : I → R.Film S.chassis p) {cost : ℝ} (pay : g.Part i → ℝ)
    (z : I) (h : ∀ j : g.Part i,
      NegativeTest (workerClock m) (R.wt m j.val.1 * b.variance Q j)
        (R.wt m j.val.1 * cost) (R.wt m j.val.1 * pay j) 0
        (fun a ↦ (b.note Q j (x a j)).point) z) :
    NegativeTest (workerClock m) (b.energy Q m g i)
      (g.mass m i * cost) (∑ j : g.Part i, R.wt m j.val.1 * pay j)
      0 (fun a ↦ (b.echo Q g (x a) i).point) z := by
  have hh := NegativeTest.pi h (b.letters A g i)
  rw [tensPi_zero] at hh
  rw [Reel.Groups.mass, Finset.sum_mul]
  exact hh

lemma dist_echo (b : Band S.chassis R) (Q : Choir A G p)
    (g : R.Groups) (x y : R.Film S.chassis p) (i : Option g.Color) (t : ℝ) :
    dist ((b.echo Q g x i).point t) ((b.echo Q g y i).point t)^2 =
     ∑ j : g.Part i, dist ((b.note Q j (x j)).point t) ((b.note Q j (y j)).point t)^2 :=
  dist_tensPi _ _ _

variable [SpliceAPI]

private lemma Signal.inTune (h : b.Signal D L k₀ r) (hq : Q.Valid)
    (j : R.Slot) {x} (hx : x.Sane ∧ x.Bounded D) :
    Q.InTune b.zoom (b.msg j) x := by
  obtain ⟨_,_,_,k,hk,hr,_⟩ := h.ready j
  exact hq.inTune h.resonant hr hx.1 (hx.2.mono ((le_max_right ..).trans hk))

open scoped Matrix.Norms.Operator in
private lemma Signal.ringer (h : b.Signal D L k₀ r)
    (m) {c w : ℝ} (hw : ∀ i, Warp (S.Idx i) L w)
    (hc : ∀ r ∈ Set.Icc (0:ℝ) 1, ∀ g ∈ S.chart.cube (c*r), ∀ i,
      ‖(S.move i g).val - 1‖ ≤ w*r) :
    b.Ringer S m D c r where
  energy {K A G p Q} hq {g i x} hx := by
    change workerClock m * (∑ j : g.Part i,
      R.rate j.val.1 * (Q.sing b.zoom (b.msg j) (x j)).variance) = _
    rw [Band.energy, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ ↦ by rw [← mul_assoc, weight m j.val,
      (h.inTune hq _ (hx j)).variance_eq])
  short {K A G p Q} hq {g i x y} hx hy {ε d} he hd hxy := by
    rw [dist_echo, Reel.Groups.mass, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    obtain ⟨a, ha, hs⟩ := hxy j
    obtain ⟨hr,hf,_,k,_,hv,_⟩ := h.ready j.val
    let u := R.rate j.val.1
    have warp := hw (R.summand j.val.1) (hq.player u) hv.valid hr hf he
      (hx j).1.step (hy j).1.step hd hs (by
        rw [mul_assoc]; apply hc _ _ a
        · rwa [← mul_assoc]
        · exact ⟨mul_nonneg (pow_nonneg he.1 _) hr.1,
            (mul_le_of_le_one_left hr.1 (pow_le_one₀ he.1 he.2)).trans hr.2⟩)
    have dxy : dist ((Q.sing b.zoom (b.msg j) (x j)).point d u)
          ((Q.sing b.zoom (b.msg j) (y j)).point d u) ≤
        d * (ε + 10*b.zoom.soot) * √u := by
      have ey := (h.inTune hq _ (hy j)).error u hd
      rw [dist_comm] at ey
      refine (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add
        ((h.inTune hq _ (hx j)).error u hd) warp) ey).trans ?_)
      exact le_of_eq (by ring)
    rw [← weight m j.val, mul_left_comm _ (workerClock m)]
    apply mul_le_mul_of_nonneg_left _ (workerClock_pos m).le
    have := pow_le_pow_left₀ dist_nonneg dxy 2
    rw [mul_pow, mul_pow, sq_sqrt u.2.le] at this
    exact this

end Band

theorem Sound.bandContact [HaveTrajectory] [SpliceAPI] [WarpAPI]
    {t : Tuner} {L} (h : Sound S t L) : BandContact S t := by
  choose w pos hw using fun i ↦ WarpAPI.warp (S.Idx i) L
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ w Finset.univ_nonempty
  have hw' j : Warp (S.Idx j) L (w i) :=
    Warp.mono _ (@hw j) (hi j (Finset.mem_univ _))
  obtain ⟨c, hc, small⟩ := small_move S (w i) (pos i)
  refine ⟨c, hc, ?_, ?_⟩
  · filter_upwards [h.raw 0] with _ hm
    intro w R k
    exact (hm k).ringer _ hw' small
  · filter_upwards [h.ink 0] with _ hs
    intro K A f hf
    exact (hs f hf).ringer _ hw' small

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
