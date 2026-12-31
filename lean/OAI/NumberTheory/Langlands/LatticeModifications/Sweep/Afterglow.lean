module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Fade
public import OAI.NumberTheory.Langlands.FareUtil
public import OAI.NumberTheory.Langlands.Probe.VerticalAPI
public import OAI.NumberTheory.Langlands.Probe.RFAPI.ProbeRF

/-!
# Remembering edge readings through full prices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open Langlands

open Langlands.DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

open Langlands.Probe Lab _root_.Filter Topology

def mist (n : ℕ) : ℝ := 1 / (n+1)

lemma mist_tends : Tendsto mist atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- Edge recovery certificate. -/
structure Afterglow (d : ℕ) (f : ℕ → Fare) (w : Fare) : Prop where
  basic : w.Basic
  rise n : Fare.Rise (2*((d:ℝ)*2)) w (f n)
  rate n : (f n).m - w.m ≤ (d*2)*mist n * (f 0).m

namespace Afterglow

variable {d : ℕ} {f : ℕ → Fare} {w w' : Fare}

lemma tends (h : Afterglow d f w) : Tendsto f atTop (𝓝 w) :=
  Fare.tendsto_of_rise_delta (δ := fun n => _)
    (by simpa using (mist_tends.const_mul ((d:ℝ)*2)).mul_const (f 0).m)
    (.of_forall fun n => ⟨h.rise n,h.rate n⟩)

lemma unique (h : Afterglow d f w) (g : Afterglow d f w') : w = w' :=
  tendsto_nhds_unique h.tends g.tends



lemma recover {I : Type*} (U : Ultrafilter I) (F : I → ℕ → Fare) (W : I → Fare)
    (h : Afterglow d f w) (g : ∀ᶠ i in U, Afterglow d (F i) (W i))
    (t : ∀ n, Tendsto (fun i => F i n) U (𝓝 (f n))) :
    Tendsto W U (𝓝 w) := by
  obtain ⟨c,l⟩ := exists_gt (f 0).m
  obtain ⟨S,j,s⟩ := Fare.compact_cage c
  have a : S ∈ U.map W := by
    change ∀ᶠ i in U, W i ∈ S
    filter_upwards [g,(t 0).fare_m.eventually (gt_mem_nhds l)] with i p q
    exact s _ p.basic ((p.rise 0).le.trans q.le)
  obtain ⟨w',_,r⟩ := j.ultrafilter_le_nhds' _ a
  change Tendsto W U (𝓝 w') at r
  have H : Afterglow d f w' :=
    ⟨Fare.basic_lim r (g.mono fun _ i => i.basic),
      fun n => Fare.rise_lim r (t n) (g.mono fun _ i => i.rise n),
      fun n => le_of_tendsto_of_tendsto ((t n).fare_m.sub r.fare_m)
        ((t 0).fare_m.const_mul _) (g.mono fun _ i => i.rate n)⟩
  rwa [h.unique H]

end Afterglow

lemma fade_tends (x : ℚ) :
    Tendsto (fun n => (fade x n : ℂ)) atTop (𝓝[Price.uhp] (-↑x)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,.of_forall fun n => (fade x n).im_pos⟩
  have t := ((Complex.continuous_ofReal.tendsto 0).comp mist_tends).mul_const Complex.I
  convert t.const_add (-↑x) using 1
  · funext n
    apply Complex.ext <;> simp [fade, show (1 / (n+1:ℝ)) = mist n from rfl]
  · simp

variable [PricingAPI] [VerticalAPI] [RFAPI] {C : DGCat.{0}} [Stable C]
lemma Drum.glow (R : Drum C) {d} (v : (axle d C).Obj) (x : ℚ) :
    Afterglow d (fun n => (R.sound d (fade x n)).fare v)
      (R.P.fare ((tap d C x).obj v)) := by
  let f n := (R.sound d (fade x n)).fare v
  change Afterglow d f _
  have T : Tendsto f atTop (𝓝 (R.P.fare ((tap d C x).obj v))) :=
    (RFAPI.limit d ⟨_,R.full⟩ x v).comp (fade_tends x)
  have r := (vertical d ⟨_,R.full⟩).rise (-x)
  have m n : 0 < mist n := by unfold mist; positivity
  refine ⟨R.P.fare_basic _,fun n => Fare.rise_lim T tendsto_const_nhds ?_, ?_⟩
  · filter_upwards [mist_tends.eventually (gt_mem_nhds (m n))] with k h
    refine ⟨r.mono (m k) h.le v,fun p => ?_⟩
    rw [mul_assoc,two_mul]
    exact add_le_add (r.charge (m k) h.le v) (r.test (m k) h.le p v)
  · intro n
    have z : mist 0 = 1 := by simp [mist]
    have u : mist n ≤ mist 0 := z.symm ▸ fade_height x n
    have := le_of_tendsto_of_tendsto
      ((mist_tends.const_sub (mist 0)).mul (T.fare_m.const_sub (f n).m))
      (((mist_tends.const_sub (mist n)).const_mul ((d:ℝ)*2)).mul_const (f 0).m)
      ((mist_tends.eventually (gt_mem_nhds (m n))).mono fun k h => r.speed (m k) h.le u v)
    simpa only [sub_zero,z,one_mul] using this


end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
