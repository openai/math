module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Shop
public import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Sell
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.PictureAPI
import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Input.PictureFlat
import OAI.NumberTheory.Langlands.EntropyGeoMetric

/-!
# Free solar polygons yield free angular taps

The polygon budget assertion at screen output immediately gives one
for outlines (polygon with uniform temperature subtracted). Taking
a sketch limit extends to any tap.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar

open EN Thread Bose MT

variable {P : GField} {s : Finset (FinPlace P)} {D : Shop P s}

/-- Free taps for polygon profiles, stated in terms of screen beams. -/
@[expose] public def Polished (D : Shop P s) : Prop :=
  ∀ (A : Lab finiteKit) (B : Body),
    ∃ x : State D.W.gen A, D.W.height x ≤ 0 ∧
      ∀ v (hv : v ∈ s) {t : ℝ}, 0 ≤ t →
        D.W.sun v (dilate t x) =
          (D.input v hv).beam.wk A ((D.input v hv).M.poly _ (t • B))

variable {K : Type} [Field K] {T : Thermal K} {G : Geo finiteKit}
  (C : Input T G)

lemma fresh_blank (A : Lab finiteKit) : T.Fresh 2 (0 : T.Tag → Empty → A → K) :=
  fun _ _ => .empty

open _root_.Filter Analysis.Langlands.Square Topology

variable (A : Lab finiteKit)

lemma exact_tap [PictureAPI] (B : Body) (k : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    warm (C.lens A (t • outline B k)) (t*k) =
      C.beam.wk A (C.M.poly _ (t • B)) := by
  have hr : Realized (t • outline B k) (t*k) (t • B) := by
    intro a ha
    rw [Pi.smul_apply, outline, B.smul_apply _ ht, smul_eq_mul]
    ring
  unfold Input.lens
  rw [C.pictureLaw.realized A (fresh_blank _) ((outline_isTap ..).smul ht)
    hr (f := fun _ => 0) (fun i => i.elim) (fun i => i.elim), Thermal.sensor_zero]
  unfold Input.showPanel
  rw [PictureAPI.body_poly]
  rfl

def angles (D : Shop P s) (A : Lab finiteKit) (p : Profile) : Frame D.W A := by
  classical
  exact fun v t => if hv : v ∈ s then (D.input v hv).lens A (t • p) else 0

def windows (D : Shop P s) (ne : s.Nonempty) : Probes D.W where
  atPlace v := v ∈ s
  has := ne
  pos {v} _ := by rw [D.wt]; exact v.toPlace.weight_pos

variable [PictureAPI]

lemma outline_sold (ne : s.Nonempty) (hs : Polished D) (B : Body) (k : ℝ) :
    (windows D ne).Sold (angles D A (outline B k)) 0 := by
  obtain ⟨x,hx,e⟩ := hs A B
  refine ⟨warm x (-k), ?_, ?_⟩
  · rw [WorldLaw.height_warm, EReal.coe_zero]
    exact hx
  · intro v hv t ht
    unfold angles
    rw [dite_eq_left (show v ∈ s from hv), dilate_warm _ _ ht,
      (D.W.sun v).map_warm, e _ hv ht, ← exact_tap _ _ _ k ht,
      warm_warm, mul_neg, add_neg_cancel, warm_zero]

lemma sketch_limit {p : Profile} (hp : IsTap p) {B : ℕ → Body} (h : Sketch p B)
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => C.lens A (t • outline (B n) n))
      atTop (𝓝 (C.lens A (t • p))) := by
  refine C.pictureLaw.tends A (fresh_blank _) (hp.smul ht)
    (fun _ => (outline_isTap ..).smul ht) ?_ ?_ (fun i => i.elim) (fun i => i.elim)
      (fun i => i.elim)
  · obtain ⟨u,hu⟩ := h.bound
    obtain ⟨w,hw⟩ := hp.bound
    refine ⟨t * max w u, fun n a ha => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht]
    apply mul_le_mul_of_nonneg_left _ ht
    rw [abs_le]
    refine ⟨?_, (hu n a ha).trans (le_max_right ..)⟩
    exact (neg_le_neg (le_max_left ..)).trans
      ((abs_le.mp (hw a ha)).1.trans (h.le n a))
  · filter_upwards [ae_arcOpen] with a ha
    apply tendsto_const_nhds.congr'
    filter_upwards [h.eq a ha] with n hn
    rw [Pi.smul_apply, Pi.smul_apply, hn]

lemma tap_sold [TradingAPI] (ne : s.Nonempty) (hs : Polished D) {p : Profile} (hp : IsTap p) :
    (windows D ne).Sold (angles D A p) 0 := by
  obtain ⟨B,hB⟩ := hp.exists_sketch
  apply (TradingAPI.ok _ _ D.W).limit (fun n => outline_sold A ne hs (B n) n)
  · intro i j v hv t ht
    simp only [angles, dite_eq_left (show v ∈ s from hv), one_smul]
    exact (D.input v hv).dist_lens_smul A (outline_isTap ..) (outline_isTap ..) ht
  · intro v hv t ht
    simp only [angles, dite_eq_left (show v ∈ s from hv)]
    exact sketch_limit _ A hp hB ht

public theorem free_lens [TradingAPI] (hs : Polished D) {p : Profile} (hp : IsTap p) :
    ∃ x : State D.W.gen A, D.W.height x = 0 ∧
      ∀ v (hv : v ∈ s) {t}, 0 ≤ t →
        D.W.sun v (dilate t x) = (D.input v hv).lens A (t • p) := by
  by_cases ne : s.Nonempty
  · obtain ⟨x, hx⟩ := tap_sold A ne hs hp
    refine ⟨x, le_antisymm ?_ (WorldLaw.height_nonneg x), ?_⟩
    · simpa using hx.cost
    · intro v hv t ht
      rw [hx.at_probe v hv ht]
      unfold angles; rw [dite_eq_left hv]
  · exact ⟨0, WorldLaw.height_zero A, fun v hv => (ne ⟨v,hv⟩).elim⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Solar
