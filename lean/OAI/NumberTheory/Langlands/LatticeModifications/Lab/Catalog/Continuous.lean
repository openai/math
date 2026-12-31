module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog.Bid
import OAI.NumberTheory.Langlands.Price.RControl
import OAI.NumberTheory.Langlands.Price.CompareBasic
import OAI.NumberTheory.Langlands.BenchFare
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# Continuity of Book prices

Price closeness can be tested by closed inequalities on fares of
individual objects. Small displacement in the tube gives uniform
price closeness, first vertically translated in component charts,
then for boundary fares and Book.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog

open Langlands
open _root_.Filter Topology

section

private structure Step (d : ℝ) (a b : Fare) : Prop where
  ctrl : Price.RControl d d (Real.exp d) a.r b.r
  mass : b.m ≤ Real.exp d * a.m
  err : ‖b.Z - a.Z‖ ≤ (Real.exp d - 1) * a.m

private def Near (d : ℝ) (a b : Fare) : Prop := Step d a b ∧ Step d b a

variable {d : ℝ} {a b : Fare} {ι : Type*} {l : Filter ι} [l.NeBot] {f g : ι → Fare}

private theorem Step.scale (h : Step d a b) {u : ℝ} (hu : 0 ≤ u) :
    Step d (u • a) (u • b) where
  ctrl := h.ctrl.smul hu
  mass := by
    rw [Fare.smul_m, Fare.smul_m, mul_left_comm]
    exact mul_le_mul_of_nonneg_left h.mass hu
  err := by
    rw [Fare.smul_Z, Fare.smul_Z, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hu, Fare.smul_m, mul_left_comm (_ - 1)]
    exact mul_le_mul_of_nonneg_left h.err hu

private theorem step_lim (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b))
    (h : ∀ᶠ i in l, Step d (f i) (g i)) : Step d a b where
  ctrl := .lim (tendsto_pi_nhds.mpr hf.fare_r) (tendsto_pi_nhds.mpr hg.fare_r)
    (h.mono fun _ hi => hi.ctrl)
  mass := le_of_tendsto_of_tendsto hg.fare_m (hf.fare_m.const_mul _) (h.mono fun _ hi => hi.mass)
  err := le_of_tendsto_of_tendsto (hg.fare_Z.sub hf.fare_Z).norm (hf.fare_m.const_mul _)
    (h.mono fun _ hi => hi.err)

private theorem near_lim (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b))
    (h : ∀ᶠ i in l, Near d (f i) (g i)) : Near d a b :=
  ⟨step_lim hf hg (h.mono fun _ hi => hi.1), step_lim hg hf (h.mono fun _ hi => hi.2)⟩

variable {C : TriCat.{0}} {P Q : Price C}

private theorem step (h : P.Close Q d) (X) : Step d (P.fare X) (Q.fare X) :=
  ⟨P.rControl Q (add_nonneg h.nonneg h.nonneg) (Real.exp_pos d).le C.exact_id
    h.disp.sends.ge h.disp.sends.low h.mass X, h.mass X, h.error X⟩

private theorem close (hd : 0 ≤ d) (h : ∀ X, Near d (P.fare X) (Q.fare X)) :
    P.Close Q d :=
  ⟨hd, Price.disp_of_low (fun _ X => (h X).1.ctrl.low) (fun _ X => (h X).2.ctrl.low),
    fun X => (h X).1.mass, fun X => (h X).1.err, fun X => (h X).2.mass,
    fun X => (h X).2.err⟩

end

variable [Price.InitialAPI] {I ι : Type} {U : UFrame I} {L : Lab ι}
  {B : Catalog U L} {P : Press B.C} {d : ℕ} {z w : ι → ℂ} {s : ℝ}

private theorem near {C : TriCat.{0}} {A : L.Chart C} (h : A.Bench d)
    (hz : z ∈ L.ctube) (hw : w ∈ L.ctube)
    (hs : 0 < s) (hs' : s ≤ 1/2) (b : L.FitsC (w - z) (s • im z)) (X) :
    Near (8*d*s) (A.fare z X) (A.fare w X) := by
  have a := tendsto_lift hz L.base_mem
  apply near_lim ((h.tendsto_fare hz X).comp a)
    ((h.tendsto_fare hw X).comp (tendsto_lift hw L.base_mem))
  filter_upwards [(tendsto_nhdsWithin_iff.mp a).2, eventually_mem_nhdsWithin] with t hu ht
  have c : (A.price (z + t • L.base)).Close (A.price (w + t • L.base)) (8*d*s) := by
    apply h.close hu hs hs'
    rw [add_sub_add_right_eq_sub]
    apply b.mono
    apply Le.smul _ hs.le
    rw [le_iff, map_add, add_sub_cancel_left, map_smul]
    exact (mem_tube.mp L.base_mem).nn.smul (show 0 < t from ht).le
  exact ⟨step c X, step c.symm X⟩

private theorem book_close (h : B.Issued d P) (hz : z ∈ L.tube) (hw : w ∈ L.tube)
    (hs : 0 < s) (hs' : s ≤ 1/2) (b : L.FitsC (w - z) (s • im z)) :
    (B.bookPrice P z).Close (B.bookPrice P w) (8*d*s) := by
  apply close (by positivity)
  intro X
  obtain ⟨x, ⟨e⟩⟩ := h.valid.exists_rep X
  rw [← Price.fare_iso _ e, ← (B.bookPrice P w).fare_iso e]
  apply near_lim (h.tendsto_bid_price hz x) (h.tendsto_bid_price hw x)
  filter_upwards [h.printed.stock.lot] with i l
  have b' := l.safe.fitsC_im b hs.le
  rw [Route.lin_sub] at b'
  have n := near l.bench (l.safe.maps_closed (L.tube_subset_ctube hz))
    (l.safe.maps_closed (L.tube_subset_ctube hw)) hs hs' b' (x.1 i)
  exact ⟨n.1.scale l.pos.le, n.2.scale l.pos.le⟩

public theorem Issued.continuousOn (h : B.Issued d P) :
    ContinuousOn (B.bookPrice P) L.tube := by
  intro z hz
  refine Price.tendsto_iff.mpr fun ε e => ?_
  let s := min (ε / (8*d+1)) (1/2)
  have hs : 0 < s := by unfold s; positivity
  have t : Tendsto (fun w => w - z) (𝓝[L.tube] z) (𝓝 0) := by
    simpa using (@tendsto_id _ (𝓝 z)).sub_const z |>.mono_left
      (nhdsWithin_le_nhds (s := L.tube))
  filter_upwards [eventually_mem_nhdsWithin,
    t.eventually ((mem_tube.mp hz).smul hs).eventually_fitsC] with w hw b
  apply (book_close h hz hw hs (min_le_right ..) b).mono
  have q : s * (8*d + 1) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp (min_le_left ..)
  linarith

end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog
