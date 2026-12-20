module

public import OAI.NumberTheory.ShaFiniteness.Flags.Rare
public import OAI.NumberTheory.ShaFiniteness.Flags.ScaledRead
public import OAI.NumberTheory.ShaFiniteness.Direct.Metric

/-!
# Readings varying across split blocks
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.AR ProbabilityTheory

universe u
variable {L : Type u} [RankLat L] [FlagTheory.{u}] {ι : Type} [Fintype ι]

namespace Blocks
variable (b : Blocks L ι)

lemma dil_mix (s : ℝ) (x : ι → F L) :
    dil s (b.mix x) = b.mix (fun i => dil s (x i)) :=
  ((b.fits_mix _).dil _).ext_restr (b.fits_mix _) fun i => by simp

lemma push_mix (e : RIso L L) (h : ∀ i, e (b.block i) = b.block i) (x : ι → F L) :
    pushF e (b.mix x) = b.mix (fun i => pushF e (x i)) := by
  unfold pushF
  refine cut_ext fun t => ?_
  simp_rw [cut_mix, e.toPush.cut_push (X := F L) (Y := F L), cut_mix]
  simp_rw [glue, e.toOrderIso.map_iSup, e.toOrderIso.map_inf, h]

variable (e : ι → RIso L L) (h : ∀ i, e i (b.block i) = b.block i)
include h

lemma displ_mix_push (x y : ι → F L) :
    displ (b.mix (fun i => pushF (e i) (x i))) (b.mix (fun i => pushF (e i) (y i))) =
      displ (b.mix x) (b.mix y) := by
  have l (a : ι → L) : len (b.glue fun i => e i (a i)) = len (b.glue a) := by
    rw [len_glue, len_glue]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← (e i).len_eq (b.block i ⊓ a i), (e i).embed.inf, h]
  refine (displ_scale_of_call zero_le_one (x := b.mix x) (y := b.mix y)
    (fun s => ?_)).trans (by simp)
  rw [one_mul, call, call, ← integral_gap_cut, ← integral_gap_cut]
  apply MeasureTheory.integral_congr_ae
  refine .of_forall fun t => ?_
  simp_rw [cut_shift, cut_mix, pushF, fun i => (e i).toPush.cut_push (X := F L) (Y := F L),
    gap, glue_inf, ← fun i => (e i).embed.inf, l]

lemma dist_mix_push (x y : ι → F L) :
    dist (b.mix (fun i => pushF (e i) (x i))) (b.mix (fun i => pushF (e i) (y i))) =
      dist (b.mix x) (b.mix y) :=
  (sq_eq_sq₀ dist_nonneg dist_nonneg).mp <|
    (dist_sq_of_displ zero_le_one ((b.displ_mix_push e h x y).trans (by simp))).trans
      (one_mul _)

end Blocks

namespace Meter

structure Splits (m : Meter (F L)) (b : Blocks L ι) : Prop where
  fixed (g : Gate) (i : ι) : m.action g (b.block i) = b.block i
  fits_eval (z : Chamber) : b.Fits (m.eval z)

namespace Splits

variable {α β : Type*}
variable {m : Meter (F L)} {b : Blocks L ι} (hm : m.Splits b)
include hm

lemma fits_ch {x} {I} (h : m.Ch I x) : b.Fits x := by
  obtain ⟨z,-,rfl⟩ := h
  exact hm.fits_eval _

lemma fits_read (r : TapeBits → α) : b.Fits (m.read r) :=
  hm.fits_eval _

lemma fits_f (u : Param) (r : TapeBits → α) : b.Fits (m.f u r) :=
  (hm.fits_read _).dil _

lemma act_mix (g : Gate) (x : ι → F L) :
    m.act g (b.mix x) = b.mix (fun i => m.act g (x i)) :=
  b.push_mix _ (hm.fixed g) _

lemma dist_mix_act (g : ι → Gate) {x y : F L} (hx : b.Fits x) (hy : b.Fits y) :
    dist (b.mix (fun i => m.act (g i) x)) (b.mix (fun i => m.act (g i) y)) = dist x y :=
  (b.dist_mix_push (fun i => m.action (g i)) (fun i => hm.fixed _ i)
    (fun _ => x) (fun _ => y)).trans (by rw [hx.mix_const, hy.mix_const])

lemma displ_mix_act (g : ι → Gate) {x y : F L} (hx : b.Fits x) (hy : b.Fits y) :
    displ (b.mix (fun i => m.act (g i) x)) (b.mix (fun i => m.act (g i) y)) = displ x y :=
  (b.displ_mix_push (fun i => m.action (g i)) (fun i => hm.fixed _ i)
    (fun _ => x) (fun _ => y)).trans (by rw [hx.mix_const, hy.mix_const])

lemma marginal_mix_act (g : ι → Gate) {x : F L} (hx : b.Fits x) :
    displ 0 (b.mix (fun i => m.act (g i) x)) = displ 0 x := by
  simpa [act, b.fits_zero.mix_const] using hm.displ_mix_act g b.fits_zero hx

lemma mixer : Rare.Mixer m b.mix where
  add hx hy := b.mix_cadd (fun i => hm.fits_ch (hx i)) (fun i => hm.fits_ch (hy i))
  gates g _ _ hx hy := hm.dist_mix_act g (hm.fits_ch hx) (hm.fits_ch hy)

variable [Nonempty ι] {ρ : ℝ} {r : ι → TapeBits → α} {s : ι → TapeBits → β}

lemma dist_mix_read_le (ht : m.Tensor)
    {t : ι → TapeBits → α} (hr : ∀ i, Balanced (r i)) (hs : ∀ i, Balanced (t i))
    (h : ∀ i, prob (fun w => r i w ≠ t i w) ≤ ρ) :
    dist (b.mix (fun i => m.read (r i))) (b.mix (fun i => m.read (t i))) ≤
      100 * √(rate (F L)) * Real.log (Nat.card α) * √√ρ :=
  hm.mixer.dist_le ht hr hs h

lemma dist_mix_read_sq
    (hr : ∀ i, Balanced (r i)) (hs : ∀ i, Balanced (s i))
    (h : ∀ i x y, r i x = r i y → s i x = s i y) :
    dist (b.mix (fun i => m.read (r i))) (b.mix (fun i => m.read (s i))) ^ 2 =
      rate (F L) * (Real.log (Nat.card α) - Real.log (Nat.card β)) := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  choose e he using fun i => (hr i).eq_of_finer (hs i) (h i)
  choose g hg using fun i => ((hr i).equiv (e i)).exists_gate ((hr j).equiv (e j))
  have er (i) : m.read (r i) = m.act (g i) (m.read (r j)) := by
    refine (m.act_read _ (hr j) (hr i) (fun x y => ?_)).symm
    rw [← (e i).injective.eq_iff (a := r i _), hg, hg, (e j).injective.eq_iff]
  have es (i) : m.read (s i) = m.act (g i) (m.read (s j)) := by
    refine (m.act_read _ (hs j) (hs i) (fun x y => ?_)).symm
    rw [← he i, ← he i, hg, hg, he, he]
  rw [funext er, funext es, hm.dist_mix_act _ (hm.fits_read _) (hm.fits_read _)]
  exact m.dist_read_sq (hr j) (hs j) (h j)

omit [Nonempty ι] in
private lemma marginal_dil_mix_read (a : ℝ) (hr : ∀ i, Balanced (r i)) (j : ι) :
    displ 0 (b.mix (fun i => dil a (m.read (r i)))) =
      displ 0 (dil a (m.read (r j))) := by
  choose g hg using fun i => (hr i).exists_gate (hr j)
  have e (i) : dil a (m.read (r i)) = m.act (g i) (dil a (m.read (r j))) := by
    rw [← m.act_read (g i) (hr j) (hr i) (by simp [hg]), act, gateAct_dil]
  rw [funext e, hm.marginal_mix_act _ ((hm.fits_read _).dil _)]

lemma law_mix_read (hr : ∀ i, Balanced (r i)) :
    displ 0 (b.mix (fun i => m.read (r i))) =
      ENNReal.ofReal (rate (F L)) • gaussianReal 0 (Real.log (Nat.card α)).toNNReal := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  rw [← m.law_read (hr j)]
  simpa using hm.marginal_dil_mix_read 1 hr j

variable (u : Param)

lemma law_mix_f (hr : ∀ i, Balanced (r i)) :
    displ 0 (b.mix (fun i => m.f u (r i))) =
      ENNReal.ofReal (rate (F L)) • gaussianReal 0 (Real.log (Nat.card α) / u.h).toNNReal := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  rw [← m.law_f u (hr j)]
  exact hm.marginal_dil_mix_read _ hr j

lemma len_mix_f (hr : ∀ i, Balanced (r i)) :
    len (b.mix (fun i => m.f u (r i))) = 0 := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  have h := congrArg (fun μ => ∫ x : ℝ, x ∂μ)
    ((hm.law_mix_f u hr).trans (m.law_f u (hr j)).symm)
  simpa [displ_mean] using h

lemma size_mix_f_sq (hr : ∀ i, Balanced (r i)) :
    size (b.mix (fun i => m.f u (r i))) ^ 2 =
      rate (F L) * (Real.log (Nat.card α) / u.h) := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  rw [← m.size_f_sq u (hr j), size, size, dist_comm _ 0, dist_comm _ 0]
  exact (dist_sq_of_displ zero_le_one ((hm.law_mix_f u hr).trans
    (by simp [m.law_f u (hr j)]))).trans (one_mul _)

lemma dist_mix_f_sq
    (hr : ∀ i, Balanced (r i)) (hs : ∀ i, Balanced (s i))
    (h : ∀ i x y, r i x = r i y → s i x = s i y) :
    dist (b.mix (fun i => m.f u (r i))) (b.mix (fun i => m.f u (s i))) ^ 2 =
      rate (F L) * ((Real.log (Nat.card α) - Real.log (Nat.card β)) / u.h) := by
  simp only [f, ← b.dil_mix, dist_dil u.ratio_pos.le,
    mul_pow, u.ratio_sq, hm.dist_mix_read_sq hr hs h]
  ring

lemma dist_mix_f_le (ht : m.Tensor)
    {t : ι → TapeBits → α} (hr : ∀ i, Balanced (r i)) (hs : ∀ i, Balanced (t i))
    (h : ∀ i, prob (fun w => r i w ≠ t i w) ≤ ρ) :
    dist (b.mix (fun i => m.f u (r i))) (b.mix (fun i => m.f u (t i))) ≤
      u.ratio * (100 * √(rate (F L)) * Real.log (Nat.card α) * √√ρ) := by
  simp only [f, ← b.dil_mix, dist_dil u.ratio_pos.le]
  exact mul_le_mul_of_nonneg_left (hm.dist_mix_read_le ht hr hs h) u.ratio_pos.le

end Splits
end Meter
end OAI.NumberTheory.ShaFiniteness
