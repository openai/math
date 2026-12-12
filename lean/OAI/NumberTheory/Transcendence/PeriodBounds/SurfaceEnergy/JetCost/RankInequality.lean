module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.AmpleStates
import OAI.NumberTheory.Transcendence.MatrixApprox.Factor
import OAI.NumberTheory.Transcendence.Shared.KroneckerRank

/-!
# Rank inequality

The increase of the leak under a shift of one argument is bounded by the shift
size times the relative rank of the matrix. At the unrestricted `Lat` level,
just use an **arbitrary** minimal-width factorization. This reduces the inequality
to a volume difference at the bottleneck (`loss_push`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost
open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit Disk ShiftedLattice CAT Filter Topology LatticeAction Matrix
open scoped Kronecker

variable {ι : Type} [Sound] {W : Env ι}

section
variable {X Y Z : Frame ι} {d : Bulk ι}

lemma loss_push (x : Lat W d X) (y : Lat W d Y)
    (P : Mats Z X) (L : Mats Y Z) (p : ∀ i, Surj (P i)) :
    loss x y (fun i => L i * P i) = loss (x.push Z P p) y L := by
  have e : x.merge y (fun i => L i * P i) = (x.push Z P p).merge y L :=
    eq_of_forall_ge_iff fun z => by rw [Lat.merge_le, Lat.merge_le, Lat.push_arrow]
  rw [loss, loss, e]

lemma loss_rank (x : Lat W d X) (y : Lat W d Y) (M : Mats Y X) {r : ℝ} (hr : 0 ≤ r) :
    loss (shift x r) y M ≤ loss x y M +
      OAI.Analysis.trim W.U (fun i => r * (M i).rank / d i) := by
  let Z : Frame ι := .mk fun i => Fin (M i).rank
  have card (i) : Fintype.card (Z i) = (M i).rank := Fintype.card_fin _
  obtain ⟨L,P,e⟩ : ∃ (L : Mats Y Z) (P : Mats Z X), ∀ i, L i * P i = M i := by
    choose L P e using fun i => MatrixApprox.factor_rank (M i)
    exact ⟨L,P,e⟩
  have p (i) : Surj (P i) := by
    have a := rank_mul_le_right (L i) (P i)
    rw [e, ← card] at a
    change Function.Surjective (P i).mulVecLin
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fintype_fun_eq_card]
    exact le_antisymm (P i).rank_le_card_height a
  have dim (i) : Z.dim i = (M i).rank := congrArg _ (card i)
  simp_rw [← dim]
  rw [← funext e, loss_push x y P L p, loss_push _ y P L p, Lat.push_shift]
  exact (loss_change _ (x.push Z P p) _ y L).trans (by
    rw [gap_self, add_zero, gap, sup_eq_left.mpr (le_shift _ hr), Lat.vol_shift,
      add_sub_cancel_left])

lemma loss_rank_le (x : Lat W d X) (y : Lat W d Y) (M : Mats Y X) {r σ : ℝ}
    (hr : 0 ≤ r) (hs : ∀ b > σ, ∀ᶠ i in W.U, ((M i).rank : ℝ) / d i ≤ b) :
    loss (shift x r) y M ≤ loss x y M + liftH (r * σ) := by
  refine (loss_rank x y M hr).trans (add_le_add le_rfl ?_)
  rw [liftH_ht, ← OAI.Analysis.trim_const, OAI.Analysis.trim_le_iff]
  intro ε hε
  obtain ⟨δ,hδ,e⟩ := exists_pos_mul_lt hε r
  filter_upwards [hs (σ + δ) (lt_add_of_pos_right _ hδ)] with i hi
  rw [mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left hi hr).trans_lt (by rw [mul_add]; gcongr)

end

variable {X Y : ThermalReg W.thermalScale} {M : PMat Y X} {d : Bulk ι} {r σ : ℝ}

lemma Easy.dLeak_rank (h : Easy X Y M) (x : Cell W X) (y : Cell W Y)
    (p : W.Fits Y.bulk d) (hr : 0 ≤ r) (hs : ∀ b > σ, ∀ᶠ i in W.U, ((M i).rank : ℝ) / d i ≤ b) :
    dLeak d (shift x r) y M ≤ dLeak d x y M + r * σ := by
  rw [← liftH_le (H := OAI.Analysis.RealGerm W.U), map_add, h.liftH_dLeak _ _ p,
    h.liftH_dLeak _ _ p, Cell.plate_shift]
  exact loss_rank_le _ _ M hr hs

lemma Easy.leak_rank (h : Easy X Y M) (x : Cell W X) (y : Cell W Y)
    (hr : 0 ≤ r) (hs : ∀ b > σ, ∀ᶠ i in W.U, ((M i).rank : ℝ) / Y.dim i ≤ b) :
    leak (shift x r) y M ≤ leak x y M + r * σ := by
  simpa only [dLeak_self] using h.dLeak_rank x y (W.fits_refl _) hr hs

lemma leak_bound (p : ComparableDims W.thermalScale X Y) (h : Fare W M r)
    {x : Cell W X} {y : Cell W Y} {s t : ℝ}
    (hx : x ≤ shift (cellO W X) s) (hy : shift (cellO W Y) t ≤ y)
    (hs : ∀ b > σ, ∀ᶠ i in W.U, ((M i).rank : ℝ) / Y.dim i ≤ b) :
    leak x y M ≤ max (r + s - t) 0 * σ := by
  let a := max (r + s - t) 0
  have ha : 0 ≤ a := le_max_right _ _
  have hr : r ≤ a + t - s := by linarith [show _ ≤ a from le_max_left ..]
  have e := ((Sends.origin p (h.mono hr)).shift s).pre hx
  have f : Sends (shift x (-a)) y M :=
    (e.shift (-a)).post (by simpa [shift_shift, add_comm a t] using hy)
  have easy := Easy.of p h
  simpa [easy.leak_zero_iff.mpr f] using easy.leak_rank (shift x (-a)) y ha hs

lemma Easy.leak_vanish (h : Easy X Y M)
    (hs : ∀ b > (0 : ℝ), ∀ᶠ i in W.U, ((M i).rank : ℝ) / Y.dim i ≤ b)
    (x : Cell W X) (y : Cell W Y) :
    leak x y M = 0 := by
  let f := clip x (cellO W X)
  let g := clip y (cellO W Y)
  let R := W.ratio X.bulk Y.bulk
  have tf : Tendsto (fun t => R * dist x (f t) + dist y (g t)) atTop (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := x)).dist
      (tendsto_clip x (cellO W X))).const_mul R).add
      ((tendsto_const_nhds (x := y)).dist (tendsto_clip y (cellO W Y)))
  refine le_antisymm (ge_of_tendsto tf ?_) (h.leak_nonneg x y)
  obtain ⟨r,hr⟩ := h.exists_fare
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have e : leak (f t) (g t) M ≤ 0 := by
    simpa using leak_bound h.peer hr (clip_strip x _ ht).1 (clip_strip y _ ht).lower hs
  exact (le_sub_iff_add_le.mpr (add_le_of_nonpos_right e)).trans
    ((le_abs_self _).trans (h.leak_dist ..))

omit [Sound] in
lemma rank_ratio_amp {w : ThermalScale ι} (X Y A : ThermalReg w) (M : PMat Y X) (i) :
    ((M i ⊗ₖ (1 : Matrix (A i) (A i) ℂ)).rank : ℝ) / (Y ◇ A).dim i =
      ((M i).rank : ℝ) / Y.dim i := by
  rw [MatrixApprox.rank_kronecker, rank_one, Nat.cast_mul]
  rw [show (Y ◇ A).dim i = _ from Y.toFrame.dim_prod A i]
  exact mul_div_mul_right _ _ (A.dim_pos i).ne'

variable [HasCellAction] [Stabilize.{1,1}] [HasInterchange] {x : Stable (Cell W) X} {y : Stable (Cell W) Y}

lemma Easy.sLeak_rank (h : Easy X Y M) (hx : Ample x) (hy : Ample y)
    (hr : 0 ≤ r) (hs : ∀ b > σ, ∀ᶠ i in W.U, ((M i).rank : ℝ) / Y.dim i ≤ b) :
    sLeak (shift x r) y M ≤ sLeak x y M + r * σ := by
  obtain ⟨A,⟨_,a⟩,_,c⟩ := seated_pair hx hy
  rw [h.sLeak_seat (a.shift_by r) c, h.sLeak_seat a c]
  exact (h.amp A).leak_rank _ _ hr (fun b hb =>
    (hs b hb).mono fun i hi => (rank_ratio_amp X Y A M i).trans_le hi)

lemma Easy.sLeak_vanish (h : Easy X Y M) (hx : Ample x) (hy : Ample y)
    (hs : ∀ b > (0 : ℝ), ∀ᶠ i in W.U, ((M i).rank : ℝ) / Y.dim i ≤ b) :
    sLeak x y M = 0 := by
  obtain ⟨A,⟨_,a⟩,_,c⟩ := seated_pair hx hy
  rw [h.sLeak_seat a c]
  exact (h.amp A).leak_vanish (fun b hb =>
    (hs b hb).mono fun i hi => (rank_ratio_amp X Y A M i).trans_le hi) _ _

lemma sLeak_bound (p : ComparableDims W.thermalScale X Y) (h : Fare W M r) {s t : ℝ}
    (hx : Ample x) (hy : Ample y)
    (hx' : x ≤ shift (sOrigin W X) s) (hy' : shift (sOrigin W Y) t ≤ y)
    (hs : ∀ b > σ, ∀ᶠ i in W.U, ((M i).rank : ℝ) / Y.dim i ≤ b) :
    sLeak x y M ≤ max (r + s - t) 0 * σ := by
  obtain ⟨A,⟨_,a⟩,_,c⟩ := seated_pair hx hy
  have k : Fare W (fun i => M i ⊗ₖ (1 : Matrix (A i) (A i) ℂ)) r := by
    simpa using h.kron Fare.one
  rw [(Easy.of p h).sLeak_seat a c]
  exact leak_bound (p.prod (.refl _)) k
    ((a.le_iff ((Seat.origin X A).shift_by s)).mpr hx')
    ((((Seat.origin Y A).shift_by t).le_iff c).mpr hy')
    (fun b hb => (hs b hb).mono fun i hi => (rank_ratio_amp X Y A M i).trans_le hi)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost
