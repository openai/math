module

public import OAI.NumberTheory.ShaFiniteness.Activation.Channels
public import OAI.NumberTheory.ShaAV.SF.Activation.Critical
public import OAI.NumberTheory.ShaFiniteness.Activation.Extract
public import OAI.NumberTheory.ShaAV.SF.Activation.Offset
public import OAI.NumberTheory.ShaFiniteness.Fee.WebPrice
public import OAI.NumberTheory.ShaFiniteness.Gauge.Buckets
public import OAI.NumberTheory.ShaFiniteness.Gauge.Vane
import OAI.NumberTheory.ShaFiniteness.FS.Full

/- Modified from ShaFiniteness.Activation.Exhibit; see also credits in ShaFiniteness. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Activation.SceneV

open OAI.NumberTheory.RankCircuits EC Jets ParamV Stage OAI.NumberTheory.HeckeWeil.AR

variable [TapeTheory] [FlagTheory.{1}]
variable {u : ParamV} {d : ActDataV u} (c : SceneV d)
variable (w : WorkshopV d (scale c.q)) (N : ℕ) [NeZero N]

open Stage.Obj OAI.NumberTheory.RankCircuits.NSA

lemma gauge_stable (ok : w.gauge.OK) {X : c.Cut} (h : c.P.Fresh w.probe X) :
    (c.P.act (w.gauge.G 0)).Stable X :=
  h (ok.Ggood 0).rat (ok.Gpure 0) fun _ => ⟨_, rfl⟩

lemma gauge_fix (ok : w.gauge.OK) {x : c.Flag} (h : ∀ t, c.P.Fresh w.probe (cut x t)) :
    warp (c.P.act (w.gauge.G 0)) x = x :=
  warp_eq fun t => c.gauge_stable w ok (h t)

lemma separates_racks : (c.racks w N).Separates c.critical.stock c.critical.debt :=
  (c.P.block_ortho _).separates (c.S.integral_block c.slot _ _) (c.P.sum_block _)

lemma rack_inf {X : c.Cut} (h : c.P.Fresh w.probe X) (i) :
    (c.racks w N).block i ⊓ X = (c.P.block (w.label N) i).map X :=
  (inf_comm ..).trans
    (Hom.map_eq_inf ((c.P.block_ortho _).sq i)
      (h.vert (Op.rat_block ..) (Op.pure_block ..) (.block ..))).symm

lemma equal_rack_fee (dvd : std N ∣ u.k d.n (scale c.q))
    {X : c.Cut} (h : c.P.Fresh w.probe X) (i j) :
    c.critical.debt ((c.racks w N).block i ⊓ X) =
    c.critical.debt ((c.racks w N).block j ⊓ X) := by
  obtain ⟨π,e,hp⟩ := Op.perm_bucket (K := d.K) (G := Gate) w.probe dvd i j
  rw [c.rack_inf w N h, c.rack_inf w N h]
  exact congrArg Neg.neg (c.S.price_block_eq c.slot (w.label N) e
    (h.vert (Op.rat_perm ..) (Op.pure_perm ..) hp) _)

lemma gauge_pres (ok : w.gauge.OK) (i) :
    (c.P.act (w.gauge.G 0)).map ((c.racks w N).block i) ≤
      (c.racks w N).mask (Set.Ici i) := by
  rw [← Blocks.mask_singleton]
  refine c.P.map_blocks_mask (ok.Ggood 0).rat fun σ x y g hn => ?_
  have h := w.gauge.triangular σ hn
  change hval (w.probe y) ≤ hval (w.probe x) at h
  unfold WorkshopV.label
  standardize with h
  exact fun he => le_trans (Set.mem_singleton_iff.mp he).ge (bucketStd_mono h)

omit [TapeTheory] [FlagTheory] in
private lemma many_small (dvd : 64 ∣ N) :
    ∃ I : Finset (Fin N), Fintype.card (Fin N) ≤ 64 * I.card ∧
      ∀ i ∈ I, -3*C0 ≤ -(2*C0) + tilt N i ∧ 2*C0 + tilt N i ≤ 2*C0 := by
  let j : Fin N := ⟨N/64, Nat.div_lt_self (NeZero.pos N) (by decide)⟩
  refine ⟨Finset.Iio j, ?_, ?_⟩
  · rw [Fintype.card_fin, Fin.card_Iio]
    exact (Nat.mul_div_cancel' dvd).ge
  intro i hi
  refine ⟨?_, add_le_of_nonpos_right (tilt_nonpos _)⟩
  have h : 64 * i.val ≤ N := (Nat.mul_le_mul_left 64
    ((Finset.mem_Iio.mp hi).le : i.val ≤ N/64)).trans (Nat.mul_div_le _ _)
  have : 0 < (N : ℝ) := by exact_mod_cast NeZero.pos N
  unfold tilt r0 C0
  field_simp
  linarith [show 64 * (i.val:ℝ) ≤ N by exact_mod_cast h]

lemma exhibit (ok : w.gauge.OK) (dvd : std N ∣ u.k d.n (scale c.q)) (many : 64 ∣ N)
    {x : c.Flag} (hx : SimpleOn c.critical.stock x) (h : ∀ t, c.P.Fresh w.probe (cut x t)) :
    tally c.critical.balance x (-(2*C0)) (2*C0) ≤
      64 * tally c.critical.balance
        (warp (c.P.act (w.gauge.G 0)) (cadd x (c.offset w N))) (-3*C0) (2*C0) := by
  have k := c.fits_racks w N h
  rw [offset, ← k.add_eq_cadd, c.critical.balance_eq]
  obtain ⟨I,hi,ht⟩ := many_small N many
  have b := ok.bijective c.P.toBAction
  unfold warp warpIso
  rw [dif_pos b]
  letI : LinearOrder (Fin N) := inferInstanceAs (LinearOrder (Fin N)ᵒᵈ)
  refine tally_extract c.goodCost (c.separates_racks w N) hx k
    (fun t i j => (c.equal_rack_fee w N dvd (h t) i j).le)
    (Hom.rIso _ b).embed ?_ (c.gauge_pres w N ok)
    (fun t => (c.gauge_stable w ok (h t)).map_eq b.1) (tilt N) _ _ _ _ I hi ht
  intro X
  exact (c.full.rational (ok.Ggood 0).rat _ _).map

end OAI.NumberTheory.ShaFiniteness.Activation.SceneV
