module

public import OAI.NumberTheory.Langlands.LatticeModifications.Marquee
public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous
import OAI.NumberTheory.Langlands.LatticeModifications.Mesh.Miss
import OAI.NumberTheory.Langlands.LatticeModifications.RiffCap
import OAI.NumberTheory.Langlands.LatticeModifications.Mesh.Panorama
import OAI.NumberTheory.Langlands.CAT0Ray
import OAI.NumberTheory.Langlands.Score.GapIntegral
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
# Kiosk

Leaf upper finite estimates: stability of one leaf and rank for a
short list of scanner samples on a tile.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mesh

open CategoryTheory.Langlands

open Real _root_.Filter
open scoped Ac

variable {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
  {Leg : Type} [Fintype Leg] {c : ClockData Leg} {h : Chassis c}
  {x : Chip} {m : Micro} {l : m.Leaf}

section
open EN
variable {G : Geo K} {v w : Vibe R G h m l}

private theorem taut (C : Caliber x v w) : w.Taut x := by
  suffices (w.leaf x).variance = (v.leaf x).variance from this.trans C.taut
  simp only [Vibe.leaf_variance, Vibe.pilotBeam_variance, Vibe.rowPart_variance,
    Vibe.rowBeam_variance, Vibe.pilot_eq C.same, C.same]

private theorem path (C : Caliber x v w) :
    dist (v.voltage x).dir (w.voltage x).dir ^ 2 =
      ∑ r, dist (v.rowVol x r).dir (w.rowVol x r).dir ^ 2 := by
  refine tendsto_nhds_unique ((Tits.tendsto_ratio _ _ 0 0).pow 2)
    ((tendsto_finsetSum _ fun _ _ => (Tits.tendsto_ratio _ _ 0 0).pow 2).congr' ?_)
  filter_upwards [eventually_ge_atTop 0] with t ht
  simp only [RayBeam.dir_ray _ ht, div_pow, ← Finset.sum_div]
  rw [Vibe.voltage_point, Vibe.voltage_point, Vibe.leaf_point, Vibe.leaf_point]
  unfold Chassis.leafLab
  rw [dist_tens_sq, Vibe.pilot_eq C.same, dist_self, sq 0, zero_mul, zero_add, dist_tensPi]
  simp only [Vibe.rowVol, RayBeam.scale, abs_of_nonneg (sq_nonneg m.M)]

/-- Bound movement by (card rows + 1)*(ε + scanner-only δ). -/
private theorem motion (C : Caliber x v w) {z Z : Fin h.g → ℝ}
    (hzz : ‖z - Z‖ ≤ m.M ^ (0.001 : ℝ)) (H : Gentle x z Z v w)
    {δ : ℝ} (hd : 0 ≤ δ) (hz : ‖z - Z‖ ≤ δ ∨ l ≠ none) :
    dist (v.voltage x).dir (w.voltage x).dir ≤
      ((Fintype.card (h.Row m l) : ℝ) + 1) * (δ + m.M ^ (-0.001 : ℝ)) := by
  have he (r : h.Row m l) : detail (z - Z) l r ≤ δ := by
    cases l with
    | none =>
      cases r with
      | inl j => exact (norm_le_pi_norm (z - Z) j).trans (hz.resolve_right (not_not.mpr rfl))
      | inr => exact hd
    | some _ => exact hd
  rw [← sq_le_sq₀ dist_nonneg (by positivity), path C, mul_pow]
  calc
    _ ≤ ∑ _r : h.Row m l, (δ + m.M ^ (-0.001 : ℝ)) ^ 2 := by
      refine Finset.sum_le_sum fun r _ => ?_
      exact pow_le_pow_left₀ dist_nonneg ((H hzz r).trans (by gcongr; exact he _)) _
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)

end

variable [GenericKit.{0}] [VelocityKit.{0}] [BT.AptAPI.{0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C] {q : Vocalist R p C}

def toll (h : Chassis c) (m : Micro) (l : m.Leaf) (δ : ℝ) : ℝ :=
  3 * (((Fintype.card (h.Row m l) : ℝ) + 1) * (δ + m.M ^ (-0.001 : ℝ)))

theorem leaf_gap (hv : q.Valid) {T U : h.Songs p m l}
    (hc : Caliber x (q.vox.vibe T) (q.vox.vibe U))
    {z Z : Fin h.g → ℝ} (hzz : ‖z - Z‖ ≤ m.M ^ (0.001 : ℝ))
    (hg : Gentle x z Z (q.vox.vibe T) (q.vox.vibe U))
    {δ : ℝ} (hd : 0 ≤ δ) (hz : ‖z - Z‖ ≤ δ ∨ l ≠ none) (s : ℝ) :
    gap (q.vox.leaf x T s) (q.vox.leaf x U s) ≤
      toll h m l δ * (m.tail * exp (-s)) := by
  obtain ⟨c, hr⟩ := hv.vocal.pair
    ((q.vox.vibe T).voltage x).dir ((q.vox.vibe U).voltage x).dir
  rw [RayBeam.speed, RayBeam.speed, hc.taut.voltage, (taut hc).voltage] at hr
  rw [q.vox.leaf_eq _ hc.taut, q.vox.leaf_eq _ (taut hc),
    ←Score.pairLaw_gap, Micro.tail_eq_leading, mul_comm, toll]
  have hi := pow_le_pow_left₀ dist_nonneg (motion hc hzz hg hd hz) 2
  rw [hr.2] at hi
  exact miss_same m.peak_pos hr.1 (by positivity) hi s

/-- Rank factor over one scanner list. -/
def kiosk (h : Chassis c) (m : Micro) (W : ℝ) (N : ℕ) : ℝ :=
  let e := N * m.M ^ (-0.001 : ℝ)
  (√(1 - m.lg⁻¹))⁻¹ *
    ((1 + (W + e)/√(2*π)) ^ h.g *
      (1 + e/√(2*π)) ^ Fintype.card (Option c.Osc))

open Riff

theorem scanner_rank (hv : q.Valid) {ι : Type} [Fintype ι] [Nonempty ι]
    {T : ι → h.Songs p m none} {N : ℕ} (hN : Fintype.card ι ≤ N)
    (hc : ∀ i j, Caliber x (q.vox.vibe (T i)) (q.vox.vibe (T j)))
    {z : ι → Fin h.g → ℝ} {o : Fin h.g → ℝ} {W : ℝ}
    (hW : W ≤ m.M ^ (0.001 : ℝ)) (hw : 0 ≤ W) (hz : ∀ i, ‖z i - o‖ ≤ W/2)
    (hg : ∀ i j, Gentle x (z i) (z j) (q.vox.vibe (T i)) (q.vox.vibe (T j)))
    (s : ℝ) :
    rk (⨆ i, q.vox.leaf x (T i) s) ≤ kiosk h m W N * (m.tail * exp (-s)) := by
  classical
  let := hv.scalar
  let y i := q.vox.vibe (T i)
  let u := (voltageRiff R q.vox.geo h x 0).reindex y
  let a := (pilotRiff R q.vox.geo h x).reindex y
  let b r := (rowRiff R q.vox.geo h x r).reindex y
  have song : u.song = (∑ r, (b r).song) + a.song := by
    rw [add_comm]
    dsimp only [u]
    rw [←song_reindex, voltage_song, map_add, map_sum]
    rfl
  obtain ⟨i⟩ : Nonempty ι := inferInstance
  let w := (a.beam i).variance
  let v r := ((b r).beam i).variance
  have he : ∑ r, v r + w = m.peak ^ 2 := by
    have H := congrArg (Song.variance i) song
    rw [map_add, map_sum] at H
    exact H.symm.trans (hc i i).taut.voltage
  have hvv : ∑ r, v r ≤ m.lg⁻¹ * m.peak^2 := (hc i i).small
  have hd : 0 < 1 - m.lg⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ m.lg_gt)
  have hwl : (1-m.lg⁻¹) * m.peak^2 ≤ w := by linarith
  have hwp : 0 < w := lt_of_lt_of_le (by positivity) hwl
  have cover : Cover q.vocal a.song (ProbabilityTheory.gaussianReal 0 w.toNNReal) := by
    refine Cover.const hv.vocal (a.beam i).dir w (a.beam i).speed fun j => ?_
    change (((y j).pilotBeam x).scale _).dir = (((y i).pilotBeam x).scale _).dir
    unfold Vibe.pilotBeam
    rw [Vibe.pilot_eq (show ∀ r, ((y j).row r).variance = ((y i).row r).variance from
      (hc j i).same)]
  have hdiff j k : ‖z j - z k‖ ≤ m.M ^ (0.001 : ℝ) :=
    (norm_sub_le_norm_sub_add_norm_sub _ o _).trans (by
      rw [norm_sub_rev o]; linarith [hz j, hz k])
  let e := m.M ^ (-0.001 : ℝ)
  let d : h.Row m none → ℝ := Sum.elim (fun _ => W) (fun _ => 0)
  let price r := 1 + (d r + N * e)/√(2*π)
  have step r : Cap q.vocal (b r).song (v r) (price r) := by
    let f j := Sum.elim (fun k => (z j - o) k) (fun _ => 0) r
    refine (Cap.path _ hv.vocal (fun j => ((b r).beam j).dir) Finset.univ
      Finset.univ_nonempty f (-(d r/2)) (d r/2) e (v r) ?_ ?_ ?_
      (fun j => ⟨j, Finset.mem_univ _, rfl⟩)).mono ?_
    · intro j _
      cases r with
      | inl k => exact abs_le.mp ((norm_le_pi_norm _ k).trans (hz _))
      | inr => simp [d, f]
    · intro j _
      exact ((b r).beam j).speed.trans ((hc j i).rowVol r)
    · intro j _ k _
      refine (hg j k (hdiff j k) r).trans ?_
      cases r <;> simp [detail, e, f, abs_sub_comm]
    · dsimp only [price]
      rw [sub_neg_eq_add, add_halves, Finset.card_univ]
      have : 0 ≤ e := by unfold e; positivity
      have : (Fintype.card ι : ℝ) ≤ N := by exact_mod_cast hN
      gcongr
      linarith
  simp_rw [show ∀ j, q.vox.leaf x (T j) s = _ from
    fun j => q.vox.leaf_eq _ (hc j j).taut s]
  rw [mul_comm]
  refine le_trans (Cap.rank_bound hv.vocal song m hwp he
    (Cap.sum hv.vocal _ step) cover s) ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Fintype.prod_sum_type]
  simp only [price, d, Sum.elim_inl, Sum.elim_inr, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, zero_add]
  dsimp only [kiosk, e]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [←one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
    ←sq_le_sq₀ (by positivity) (by positivity), mul_pow, sq_sqrt hd.le, sq_sqrt hwp.le, mul_comm]
  exact hwl

end OAI.NumberTheory.Langlands.LatticeModifications.Mesh
