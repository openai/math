module

public import OAI.Probability.Langlands.Amal.Projectors.Switchboard
public import OAI.Probability.Langlands.Amal.Projectors.Town.District
import OAI.NumberTheory.Langlands.Meter.MulJoint
import OAI.NumberTheory.Langlands.RankPP.RankComplete

/-!
# Voices varying with the row

Apply grid spectral data in a packed realization of all blocks. Obtain
a cocycle and a voice (pipeline from `beam` cells on row × block to
ball-valued label) which obeys the section relation except for
independence. In fact it *violates* independence.
-/

noncomputable section

namespace OAI.Probability.Langlands.Amal.Projectors

open NumberTheory.Langlands

open GridSpectrum Meter _root_.MeasureTheory WireSys
open scoped Ac Analysis.Langlands.RealOrth

variable {A B : Ac.{0}}
  [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
  [Tensor B] [Abel B] [Measured B]

section Transit

variable {G V : Type} [Group G] [MeasurableSpace G] [MeasurableSpace V]
  [MulAction G V] [MeasurableSMul₂ G V]
  {W R : A}

/-- The shared-battery clause of sectionhood. -/
@[expose] public def Transit (u : Stamp (W ⊗ₒ W) G) (v : Stamp (R ⊗ₒ W) V) : Prop :=
  (u.lcyl R).Joint (v.cyl13 W) ∧
  ((u.lcyl R).prod (v.cyl13 W)).map (fun z => z.1 • z.2) measurable_smul = v.cyl12 W

variable [LengthComplete A] [StandardBorelSpace G] [StandardBorelSpace V]

private theorem transit_of_read {u : Stamp (W ⊗ₒ W) G} {v : Stamp (R ⊗ₒ W) V}
    {X : A} {q : Port (R ⊗ₒ W ⊗ₒ W) X} (hX : 0 < len A X)
    {Ω : Type} [MeasurableSpace Ω] {m : Stamp X Ω} {f g h}
    (hf : m.Read (tap q (u.lcyl _)) f)
    (hg : m.Read (tap q (v.cyl13 _)) g)
    (hh : m.Read (tap q (v.cyl12 _)) h)
    (hs : ∀ᵐ t ∂m.measure, h t = f t • g t) : Transit u v := by
  have hp := outlet_pos q hX
  have hj := ((commute_push_iff hp).mp (hf.joint hg).commute).joint
  refine ⟨hj,push_injective hp ?_⟩
  dsimp only
  erw [push_map,hj.push_prod]
  exact (hh.eq ((hf.prod hg).map (fun z => z.1 • z.2) measurable_smul) hs).symm

end Transit

namespace Town

variable [LengthComplete A]
  {μ : Measure (Square ℝ)} {k : ℝ} {j : TFun A B}
  {b : Bridge j (probAll μ k)}
  (T : Town b)
  (D : Data (μ.map (threshold k)))

private theorem playback [IsFiniteMeasure μ] :
    ∃ (m : Stamp T.V (Square Bool))
      (u : Stamp (T.W ⊗ₒ T.W) (Orth D.n))
      (n : Stamp (b.row ⊗ₒ T.W) Extra),
      m.measure = μ.map (threshold k) ∧
      (∀ {i l q}, Duo (T.house i) (T.house l) q →
        m.Read (tap q u) (fun s => D.O (test.cross i l s))) ∧
      (∀ t, glow n t = T.beam t) ∧
      (∀ {i c q}, Duo (T.extra c) (T.house i) q →
        m.Read (tap q (n.map D.v D.measurable_v)) (fun s => D.v (test.extra i c s))) := by
  obtain ⟨m,hm,hm'⟩ := T.billboard.stamp
  obtain ⟨r,hr⟩ := T.fan_label m hm
  obtain ⟨n,hn,h⟩ := T.beam_label m hm
  refine ⟨m,r.map D.O D.measurable_O,n,hm', ?_, hn, ?_⟩
  · intro i l q hq
    rw [tap, push_map]
    exact (hr hq).map ..
  · intro i c q hq
    rw [tap, push_map]
    exact (h hq).map ..

public theorem resonance [IsFiniteMeasure μ] :
    ∃ (u : Stamp (T.W ⊗ₒ T.W) (Orth D.n)) (n : Stamp (b.row ⊗ₒ T.W) Extra),
      (∀ t, glow n t = T.beam t) ∧
      (ofCategory A).IsCocycle T.W u ∧
      Transit u (n.map D.v D.measurable_v) ∧
      ¬ Agree (n.map D.v D.measurable_v) (n.map D.v D.measurable_v) := by
  obtain ⟨m,u,n,hm,hu,hn,hv⟩ := T.playback D
  have hW : 0 < (ofCategory A).mass T.W := by
    rw [mass_ofCategory,W,T.island.len_one]
    exact zero_lt_one
  have hV : 0 < len A T.V := by rw [V,T.all.len_one]; exact zero_lt_one
  refine ⟨u,n,hn,⟨hW,?_⟩,?_,?_⟩
  · obtain ⟨q,hq⟩ : ∃ q, Trio (T.house 0) (T.house 1) (T.house 2) q :=
      T.all.three (i := .inl 0) (j := .inl 1) (k := .inl 2) (by simp) (by simp) (by simp)
    have h := (hu hq.first).hasMul (hu hq.back) (hu hq.outside) (by
      rw [hm]; exact D.cocycle test)
    rw [← tap_tap, tap_12, ← tap_tap, tap_lcyl, ← tap_tap, tap_13] at h
    exact h.of_push (outlet_pos q hV)
  · obtain ⟨q,hq⟩ : ∃ q, Trio (T.extra false) (T.house 0) (T.house 1) q :=
      T.all.three (i := .inr false) (j := .inl 0) (k := .inl 1) (by simp) (by simp) (by simp)
    have hx := hu hq.back
    have hy := hv hq.outside
    have hz := hv hq.first
    rw [← tap_tap, tap_lcyl] at hx
    rw [← tap_tap, tap_13] at hy
    rw [← tap_tap, tap_12] at hz
    exact transit_of_read hV hx hy hz (by rw [hm]; exact D.section_eq test)
  · obtain ⟨q,hq⟩ : ∃ q, Trio (T.extra false) (T.extra true) (T.house 0) q :=
      T.all.three (i := .inr false) (j := .inr true) (k := .inl 0) (by simp) (by simp) (by simp)
    have hx := hv hq.outside
    have hy := hv hq.back
    intro he
    unfold Agree at he
    rw [← tap_tap, tap_13, he] at hx
    rw [← tap_tap, tap_lcyl] at hy
    have ha := hx.ae_eq hy
    rw [hm] at ha
    exact (D.varies test).ne' ha

end Town
end OAI.Probability.Langlands.Amal.Projectors
