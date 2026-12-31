module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Dawn.Atom
import OAI.NumberTheory.Langlands.JPartition.Partition

/-! Thin dawns and convergence. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Multiplicative
open scoped Classical NNReal ENNReal

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky

open MeasureTheory.Langlands
open TimeGroup

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K]
  [BorelSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [SecondCountableTopology K]
  {C : Type} [MetricSpace C] [MeasurableSpace C] [BorelSpace C]
  [CompactSpace C]
  {l : Label K C} {e A : Amp} {I : Finset ℤ}

def Thin (F : Palette l) (δ : ℝ) : Prop :=
  ∀ b, ∀ x ∈ closure (F.cell b), dist (F.rep b) x ≤ δ

lemma palette_exists (l : Label K C) {δ} (hδ : 0 < δ) : ∃ F : Palette l, Thin F δ := by
  obtain ⟨P, hP⟩ := JPartition.exists_mesh (μ := (haarProb K).map l.mark) .univ
    (fun s => ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ δ) (by
      intro z _
      refine ⟨Metric.ball z (δ/2), Metric.ball_mem_nhds _ (by positivity),
        fun _ h x hx y hy => ?_⟩
      have := Metric.mem_ball.mp (h hx)
      have := Metric.mem_ball.mp (h hy)
      linarith [dist_triangle_right x y z])
  let T := {b : P.ι // (P.cell b).Nonempty}
  have jordan (b : T) : JordanSet (mapOrZero l.mark (haarProb K)) (P.cell b.val) := by
    rw [mapOrZero_eq_map l.cont.measurable.aemeasurable]
    exact P.jordanSet_cell _
  refine ⟨⟨T, fun b => P.cell b.val, ?_, jordan,
    fun b => b.property.choose, fun b => b.property.choose_spec, fun b =>
      ⟨_, (P.jordanSet_cell b.val).preimage' l.cont
        ⟨l.cont.measurable, Measure.AbsolutelyContinuous.rfl⟩
        (isClosed_closure.preimage l.cont).isCompact⟩,
    fun _ => rfl⟩, ?_⟩
  · intro x
    obtain ⟨b,hb⟩ := Set.mem_iUnion.mp (show x ∈ ⋃ i, P.cell i by rw [P.iUnion_cell]; trivial)
    exact ⟨⟨b,_,hb⟩, hb, fun c hc => Subtype.ext (by_contra fun hn =>
      Set.disjoint_left.mp (P.disjoint_cell hn) hc hb)⟩
  · exact fun b => hP b.val _ (subset_closure b.property.choose_spec)

variable {L : Lens l e A I}

structure Thins (d : ℕ → Dawn L) (δ : ℕ → ℝ) : Prop where
  lim : Tendsto δ atTop (𝓝 0)
  narrow : ∀ n, (d n).g.w < δ n
  thin : ∀ n, Thin (d n).F (δ n)

lemma Rises.thins (h : Rises L) : ∃ d : ℕ → Dawn L, ∃ δ, Thins d δ := by
  obtain ⟨δ, -, pos, lim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose F hF using fun n => palette_exists l (pos n)
  choose d hd hn using fun n => h (F n) _ (pos n)
  exact ⟨d, δ, lim, hn, fun n => hd n ▸ hF n⟩

namespace Thins

variable {d : ℕ → Dawn L} {δ : ℕ → ℝ} (h : Thins d δ)
include h

lemma ratio : Tendsto (fun n => Real.exp (d n).g.w ^ 3) atTop (𝓝 1) := by
  have hw : Tendsto (fun n => (d n).g.w) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.lim
      (fun n => (d n).g.pos.le) (fun n => (h.narrow n).le)
  simpa using hw.rexp.pow 3

lemma wall_limit (f : Page C A) {s : Finset ℤ} (hs : s ⊆ I) :
    Tendsto (fun n => (d n).printWall f s) atTop (𝓝 (clip l e s f)) := by
  refine Profile.tendsto_of_dominated (roof K e A I) (Eventually.of_forall fun z => ?_)
    (Eventually.of_forall fun _ => (wall_fits _).le)
  rw [clip_apply]
  unfold Dawn.printWall
  by_cases hz : z.1.toAdd ∈ box e I
  case neg =>
    rw [ite_eq_right (fun hh => hz (box_mono hs hh))]
    simp_rw [wall_zero _ hz]
    exact tendsto_const_nhds
  obtain ⟨i, hi, hz⟩ := Set.mem_iUnion₂.mp hz
  let j := (⟨i, hi⟩ : I)
  choose a ha using fun n => ((d n).g.partition j _ hz).exists
  choose b hb using fun n => ((d n).F.partition (l.mark z.2)).exists
  simp only [wall_eval _ (ha _) (hb _), Finset.mem_univ, ite_true, Dawn.sample]
  by_cases hjs : j.val ∈ s
  · rw [ite_eq_left (band_box hjs hz)]
    simp only [ite_eq_left hjs]
    have hh : Tendsto (fun n => (ofAdd (tick e i ((d n).g.sample (a n)).val),
        (d n).F.rep (b n))) atTop (𝓝 (l.stamp z)) := by
      refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
        (fun n => ?_) h.lim)
      rw [Prod.dist_eq]
      refine max_le ?_ (h.thin n _ _ (subset_closure (hb n)))
      rw [dist_comm]
      exact ((d n).g.close _ _ _ (ha n)).trans (h.narrow n).le
    exact ((continuous_subtype_val.comp f.continuous).tendsto _).comp hh
  · have hn : z.1.toAdd ∉ box e s := by
      intro hx
      obtain ⟨k, hk, hkx⟩ := Set.mem_iUnion₂.mp hx
      exact hjs (show i ∈ s from band_unique hkx hz ▸ hk)
    simp only [ite_eq_right hjs, ite_eq_right hn]
    exact tendsto_const_nhds

lemma links {i} (hi : i ∈ I) (j : ℕ+) (hj : i+j ∈ I) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ᵐ t ∂(d n).law.toMeasure,
      (t.2 i, t.2 (i+j)) ∈ Metric.cthickening ε (L.J.edge j) := by
  filter_upwards [h.lim.eventually (gt_mem_nhds hε)] with n hn
  refine (d n).law_ae fun a o ho => ?_
  obtain ⟨p,hp,ph,pk⟩ := (d n).reach a o ho ⟨i, hi⟩ ⟨_, hj⟩ j rfl
  refine Metric.mem_cthickening_of_dist_le _ _ _ _ hp ?_
  rw [Prod.dist_eq]
  simp only [Dawn.point, dite_eq_left hi, dite_eq_left hj]
  exact (max_le (h.thin n _ _ ph) (h.thin n _ _ pk)).trans (le_of_lt hn)

end Thins
end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
