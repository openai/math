module

public import OAI.NumberTheory.Langlands.LatticeModifications.PriceLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Tuned
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Ink.InkRipe
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Big
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Band profiles at high resolution
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates
open Real Compression Filter

lemma often_resonant [ShellAPI] : ∀ᶠ m in comap Micro.M atTop, Resonant m := by
  filter_upwards [ShellAPI.fire,brashM] with m h hm
  exact ⟨h, by growth unfold [Micro.soot] [hm]⟩

variable {Leg : Type} {c : ClockData Leg} {h : Chassis c}
  {R : Reel c} {K : LabelKit} {A : RateAtlas K} {p : Nat.Primes}
  {G : EN.Geo K} {Q : Choir A G p}
  {m : Micro} {B L : ℝ}

lemma wt_clock (R : Reel c) (m : Micro) (k : R.Packet) :
    R.wt m k = workerClock m * R.rate k := by
  unfold Reel.wt workerClock; ring

lemma part_le_total (g : R.Groups) (m : Micro) (i : Option g.Color) :
    g.mass m i ≤ R.total m := by
  classical
  have e : (∑ j : g.Part i, R.wt m j.val.1) =
      ∑ j ∈ Finset.univ.map (Function.Embedding.subtype (fun j => g.group j = i)), R.wt m j.1 :=
    by rw [Finset.sum_map]; rfl
  rw [Reel.Groups.mass,e]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => (R.wt_pos m _).le

namespace Band

structure Noisy (b : Band h R) (m : Micro) (B L : ℝ) : Prop extends b.Ready m B L where
  resonant : Resonant b.zoom
  little : b.zoom.lg ^ 11 ≤ B

namespace Noisy

variable {b : Band h R} (hb : b.Noisy m B L)
include hb

lemma disp (hq : Q.Valid) (j : R.Slot) :
    (b.msg j).disp (G.pull (A 1)) 1 ∈ Set.Icc 0 B :=
  let d := (hb.resonant.shell (hq.player 1) (hb.ripe j)).disp
  ⟨(by positivity : 0 ≤ b.zoom.lg^4).trans d.1, d.2.trans hb.little⟩

lemma energy (hq : Q.Valid) (g : R.Groups) (i : Option g.Color) :
    b.energy Q m g i ∈ Set.Icc 0 (B^2) := by
  refine ⟨Finset.sum_nonneg fun j _ => mul_nonneg (R.wt_pos m _).le (hb.disp hq j).1, ?_⟩
  rw [sq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    ((part_le_total g m i).trans hb.total) hb.pos.le)
  rw [Reel.Groups.mass,Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hb.disp hq j).2 (R.wt_pos m _).le

variable [SpliceAPI]

lemma tuned (hq : Q.Valid) {x : R.Film h p} (hx : Reel.Reasonable x L) (j) :
    Q.InTune b.zoom (b.msg j) (x j) :=
  hq.inTune hb.resonant (hb.ripe j) (hx j).1 (hx j).2

lemma echo (hq : Q.Valid) (g : R.Groups) (i : Option g.Color) {x : R.Film h p}
    (hx : Reel.Reasonable x L) :
    (b.echo Q g x i).energy m = b.energy Q m g i := by
  simp only [Echo.energy,Band.echo,note,RayBeam.pi,RayBeam.take,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [(hb.tuned hq hx j).variance_eq,wt_clock,mul_assoc]

end Noisy

lemma dist_echo_le (b : Band h R) (m : Micro) (g : R.Groups) (i : Option g.Color) (d : ℝ)
    (x y : R.Film h p) {ε : ℝ} (hε : 0 ≤ ε)
    (he : ∀ j : g.Part i, dist ((b.note Q j (x j)).point d) ((b.note Q j (y j)).point d)
      ≤ ε * √(R.rate j.val.1)) :
    √(workerClock m) * dist ((b.echo Q g x i).point d) ((b.echo Q g y i).point d)
      ≤ ε * √(R.total m) := by
  have H : 0 ≤ R.total m := Finset.sum_nonneg fun _ _ => (R.wt_pos m _).le
  apply le_of_sq_le_sq _ (by positivity)
  simp only [Band.echo,RayBeam.pi,mul_pow,sq_sqrt H,
    sq_sqrt (workerClock_pos m).le,EN.dist_tensPi,Finset.mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (part_le_total g m i) (sq_nonneg ε))
  rw [Reel.Groups.mass,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (he j) 2) (by positivity)).trans ?_
  rw [mul_pow,sq_sqrt (R.rate _).property.le,wt_clock]
  exact le_of_eq (by ring)

end Band

variable [Fintype Leg] [ShellAPI]

lemma heat_noisy (t : Tuner) (h : Chassis c) :
    ∀ᶠ s in atTop,
      (∀ {K : LabelKit} {A : RateAtlas K} {q : Setup A t h s}, q.Fits →
        q.band.Noisy q.m (cap s) (body s)) := by
  have ha := eventually_all.mpr fun a => Ink.prepared t (h.Ax a)
  have hr := (tendsto_comap_iff.mpr Ink.tendsto_zoom_M).eventually often_resonant
  filter_upwards [ha,hr,big] with s ha hr hs
  intro K A q hq
  refine ⟨⟨cap_pos _,?_,fun j => (ha _).2 _ (hq.size.level_bound j),hq.size.total⟩,hr,?_⟩
  · change _ ≤ (Ink.zoom s).M
    growth unfold [cap,pot] [hs,Ink.zoom_lg hs.1,(Ink.zoom s).exp_lg]
  · change (Ink.zoom s).lg ^ _ ≤ _
    growth unfold [cap,pot] [hs,Ink.zoom_lg hs.1]

lemma raw_noisy (t : Tuner) (h : Chassis c) :
    ∀ᶠ m in comap Micro.M atTop,
      (∀ l r, Ripe m (h.msg t m l r)) →
      ∀ {w : Stock m} {R : Reel c} {k : Hire w R} {g}, k.RawFits g →
        (k.raw t h).Noisy m (rawCap m) m.coarse := by
  filter_upwards [often_resonant,brashM] with m hr hm
  intro h w R k g hk
  refine ⟨⟨rawCap_pos _,?_,fun j => h _ _,hk.total⟩,hr,?_⟩
  · change _ ≤ m.M
    growth unfold [rawCap] [hm]
  · change m.lg ^ _ ≤ _
    growth unfold [rawCap] [hm]

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
