module

public import OAI.NumberTheory.ShaFiniteness.Flags.MixRead
import OAI.NumberTheory.ShaFiniteness.Flags.LayeredEq
import OAI.NumberTheory.ShaFiniteness.Flags.DialIndep

/-!
# Clipping the archimedean image

Nested readings `r` (fine) and `s` (coarse), possibly mixed across blocks.
Clip the score of the latter. We need a lower bound on the pairing with
the fine reading. In particular, if clipping has small but **absolute**
tail cost on the coarse reading, we do not want to multiply that cost
by the (potentially large) norm of the fine reading.

Their joint presentation, up to a gate per block (hence preserving pairing),
is the reading of a pair and of its first component. Thus the fine reading
is the coarse one plus an orthogonal flag on independent bits. This summand
also pairs to zero with the clipped coarse reading by independence of levels.
This gives the lower bound below.

Cf. `Meter.Splits.dist_mix_read_sq` for the recoding trick without clipping.
-/

namespace OAI.NumberTheory.ShaFiniteness.Meter.Splits

open OAI.NumberTheory.HeckeWeil.AR
universe v

variable {L : Type v} [RankLat L] [FlagTheory.{v}] {ι : Type} [Fintype ι]

private lemma clip_mix (b : Blocks L ι) (x : ι → F L) (a c : ℝ) :
    clip (b.mix x) a c = b.mix (fun i => clip (x i) a c) :=
  ((b.fits_mix _).clip a c).ext_restr (b.fits_mix _) (by simp)

variable {α β : Type*} {m : Meter (F L)} {b : Blocks L ι}
    (hm : m.Splits b)

include hm

lemma size_mix_act (g : ι → Gate) {x : F L} (hx : b.Fits x) :
    size (b.mix (fun i => m.act (g i) x)) = size x := by
  simpa [size, act, b.fits_zero.mix_const] using hm.dist_mix_act g hx b.fits_zero

lemma pair_mix_act (g : ι → Gate) {x y : F L} (hx : b.Fits x) (hy : b.Fits y) :
    pair (b.mix (fun i => m.act (g i) x)) (b.mix (fun i => m.act (g i) y)) = pair x y := by
  rw [pair, pair, hm.size_mix_act g hx, hm.size_mix_act g hy, hm.dist_mix_act g hx hy]

public lemma clip_mix_f [Nonempty ι] (hrate : rate (F L) = 1)
    (u : Param) (a c : ℝ) {r : ι → TapeBits → α} {s : ι → TapeBits → β}
    (hr : ∀ i, Balanced (r i)) (hs : ∀ i, Balanced (s i))
    (h : ∀ i x y, r i x = r i y → s i x = s i y) :
    let coarse := b.mix (fun i => m.f u (s i))
    let fine := b.mix (fun i => m.f u (r i))
    pair coarse (clip coarse a c) ≤ pair fine (clip coarse a c) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  choose e he using fun i => (hr i).eq_of_finer (hs i) (h i)
  obtain ⟨p,-⟩ := (hs i₀).exists_reg (dependsOn_univ _)
  obtain ⟨q,d⟩ := ((hr i₀).equiv (e i₀)).snd.exists_reg_fresh p.bits
  let both : TapeBits → _ := fun w => (p w, q w)
  have hb : Balanced both := (p.prod q d.symm).balanced
  choose g hg using fun i => ((hr i).equiv (e i)).exists_gate hb
  have er (i) : m.f u (r i) = m.act (g i) (m.f u both) := by
    refine (m.act_f u _ hb (hr i) (fun x y => ?_)).symm
    rw [← hg i, ← hg i, (e i).injective.eq_iff]
  have es (i) : m.f u (s i) = m.act (g i) (m.f u p) := by
    refine (m.act_f u _ p.balanced (hs i) (fun x y => ?_)).symm
    rw [← he i, ← he i, hg, hg]
  dsimp only
  rw [funext er, funext es, clip_mix]
  simp_rw [act, ← gateAct_clip]
  have fits := (hm.fits_f u p).clip a c
  rw [hm.pair_mix_act g (hm.fits_f u _) fits, hm.pair_mix_act g (hm.fits_f u _) fits,
    m.f_prod u hb]
  have independent : pair (m.f u q) (clip (m.f u p) a c) = 0 := by
    rw [pair_eq_prod₂ hrate, len_f, zero_mul]
    intro s t
    rw [cut_clip]
    split_ifs
    · rw [inf_top_eq, len_top, total_obj, hrate, mul_one]
    · exact (m.ch_f u q.balanced q.dep).len_inf (m.ch_f u p.balanced p.dep)
        hrate (Finset.disjoint_coe.mpr d) s t
    · rw [inf_bot_eq, RankLat.len_bot, mul_zero]
  simpa only [independent, add_zero] using pair_cadd (m.f u p) (m.f u q) (clip (m.f u p) a c)

end OAI.NumberTheory.ShaFiniteness.Meter.Splits
