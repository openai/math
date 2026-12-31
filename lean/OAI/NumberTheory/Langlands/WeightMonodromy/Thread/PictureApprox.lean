module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.PictureAPI
import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Input.PictureTensor
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.PaintProof

/-!
# Painting window upgrades

For fixed base, unchanged readings, approximate the arbitrary image by
actual PL upgrades in the same band and preserving energy/height bounds.
Convergence in the entropy geometry, with distance independent of
the readings.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

open Analysis.Langlands.Square MT EN Plate Filter Topology
open Bose (Body Band)

variable {ι : Type}

/-- Simultaneous admissibility condition on upgrade images. -/
def Images (q : ℕ) (g : ι → Image) : Prop :=
  ∀ i, ∃ I, Narrow (Real.log q) I ∧ Mask (g i) I

namespace Images

variable {q : ℕ} {g : ι → Image} (hg : Images q g)

lemma frame (hg : Images q g) (i : ι) : Frame (g i) :=
  let ⟨_,_,h⟩ := hg i
  h.toFrame

private lemma bands (hg : Images q g) : ∃ b : ι → ℝ, ∀ i, Mask (g i) (interval q (b i)) := by
  suffices ∀ i, ∃ x, Mask (g i) (interval q x) by
    choose x hx using this
    exact ⟨x,hx⟩
  intro i
  obtain ⟨_,n,m⟩ := hg i
  obtain ⟨x,hx⟩ := interval_exists n
  exact ⟨x,m.widen hx⟩

include hg

lemma energy {i} {d} (h : EnergyLE (g i) d) (n : ℕ) (z : ℂ) :
    paint (g i) n z ≤ d :=
  (hg.frame i).paint_ok.energy h n z

lemma paint_band (hq : ι → 0 < q) (n : ℕ) (i : ι) :
    ∃ a, Band a (q*a) (paint (g i) n) := by
  obtain ⟨b,h⟩ := hg.bands
  refine ⟨Real.exp (-(b i)),?_⟩
  rw [← exp_edge (hq i)]
  exact (hg.frame i).paint_ok.band (h i).band _

end Images

namespace Input

variable [PictureAPI] {K : Type} [Field K] {T : Thermal K} {G : Geo finiteKit}
  (C : Input T G) {L : Lab finiteKit} [Fintype ι]
  {q : ℕ} {y z : T.Tag → ι → L → K}
  {g : ι → Image} {p : Profile}

/-- Distances within an apartment are independent of the readings. -/
lemma picture_dist_eq (hy : T.Fresh q y) (hz : T.Fresh q z)
    (hp : IsTap p) {p'} (hp' : IsTap p') {g'}
    (hg : ∀ i, ∃ I, Narrow (Real.log q) I ∧ Mask (g i) I ∧ Mask (g' i) I) :
    dist (C.picture L p g y) (C.picture L p' g' y) =
      dist (C.picture L p g z) (C.picture L p' g' z) := by
  have h := (C.pictureLaw.metric L hy hp hp' hg).trans
    (C.pictureLaw.metric L hz hp hp' hg).symm
  simpa using congrArg Real.sqrt h

lemma picture_dist_zero_eq (hy : T.Fresh q y) (hz : T.Fresh q z)
    (hp : IsTap p) (hg : Images q g) :
    dist 0 (C.picture L p g y) = dist 0 (C.picture L p g z) := by
  have tap : IsTap 0 := .const _
  have m : ∀ i, ∃ I, Narrow (Real.log q) I ∧ Mask 0 I ∧ Mask (g i) I := by
    intro i
    obtain ⟨_,n,a⟩ := hg i
    exact ⟨_,n,mask_zero _,a⟩
  simpa only [C.pictureLaw.zero L tap hy,C.pictureLaw.zero L tap hz,C.pictureLaw.lens_zero]
    using C.picture_dist_eq (g := 0) hy hz tap hp m

/-- Approximation uniform over all fresh readings. -/
theorem uniform_paint (hp : IsTap p) (hg : Images q g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ {y : T.Tag → ι → L → K}, T.Fresh q y →
      dist (C.picture L p g y)
        (C.picture L p (fun i => shadow (paint (g i) n)) y) < ε := by
  by_cases e : ∃ z : T.Tag → ι → L → K, T.Fresh q z
  swap
  · exact Eventually.of_forall fun _ _ hy => (e ⟨_,hy⟩).elim
  obtain ⟨z,hz⟩ := e
  obtain ⟨b,h⟩ := hg.bands
  let Q : Plate ι := ⟨p,g⟩
  let P (n : ℕ) : Plate ι := ⟨p,(Q.approx n).ink⟩
  have good : Good q b Q := ⟨hp,h⟩
  have dev : Develop q b P Q := by
    have a := good.approx hz.q_pos
    exact ⟨fun n => ⟨hp,(a.good n).hg⟩, good.const.tb, good.const.tc, a.gb, a.gc⟩
  filter_upwards [Metric.tendsto_nhds.mp (C.tendsto_picture hz good dev) ε hε] with n hn y hy
  have m := fun i => (dev.good n).hg i
  change dist _ (C.picture L p (P n).ink y) < ε
  rw [C.picture_dist_eq hy hz hp hp (fun i => ⟨_,interval_narrow ..,h i,m i⟩), dist_comm]
  exact hn

theorem show_paint (hy : T.Fresh q y)
    (hp : IsTap p) {t B} (hB : Realized p t B) (hg : Images q g) (n : ℕ) :
    C.showPanel (T.sensor L B (fun i => paint (g i) n) y) =
      warm (C.picture L p (fun i => shadow (paint (g i) n)) y) t :=
  (C.pictureLaw.realized L hy hp hB (hg.paint_band hy.q_pos n) (fun _ => .rfl)).symm

end Input
end OAI.NumberTheory.Langlands.WeightMonodromy.Thread
