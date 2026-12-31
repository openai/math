module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Podium
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Podium.PictureRaw
import OAI.NumberTheory.Langlands.BenchFare
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.StencilCone
import OAI.NumberTheory.Langlands.Price.Vertical
import OAI.NumberTheory.Langlands.Price.DContinuous
import OAI.NumberTheory.Langlands.Price.Scale

/-!
Horizontal comparisons, including for scaled fares on the boundary.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak.Podium

open Langlands

open Lab Langlands.DG _root_.Filter Topology

variable {V : Podium} {K : Key} {η : ℝ}

public lemma edge {z : ℂ} (hz : 0 < z.im) (a : ℝ) :
    pos z (-a) ∈ (orthant Bool).ctube := by
  refine orthant_ctube.mpr ?_
  rintro (_|_)
  · simp [pos]
  · exact hz.le

public lemma Valid.edge_limit (h : V.Valid K η) {z : ℂ} (hz : 0 < z.im)
    (a : ℝ) (X : V.C.Obj) :
    Tendsto (fun t : ℝ => (V.P.price (pos z ⟨-a,t⟩)).fare X) (𝓝[>] 0)
      (𝓝 (V.fare z (-a) X)) := by
  refine (h.bench.tendsto_fare (edge hz a) X).comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
  · apply tendsto_pi_nhds.mpr
    rintro (_|_)
    · rw [show pos z (-a) false = ⟨-a,0⟩ by apply Complex.ext <;> simp [pos]]
      have c : Continuous (fun t => (⟨-a,t⟩ : ℂ)) := by
        have e (t : ℝ) : (⟨-a,t⟩ : ℂ) = -a + t * Complex.I := by
          apply Complex.ext <;> simp
        simp only [e]; fun_prop
      exact c.continuousWithinAt
    · exact tendsto_const_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    refine orthant_tube.mpr ?_
    rintro (_|_)
    · exact ht
    · exact hz

public lemma Valid.edge_cont (h : V.Valid K η) {z : ℂ} (hz : 0 < z.im)
    (X : V.C.Obj) : Continuous (fun a : ℝ => V.fare z (-a) X) := by
  refine (h.bench.continuousOn_fare X).comp_continuous ?_ (edge hz)
  apply continuous_pi
  rintro (_|_) <;> simp only [pos] <;> simp <;> fun_prop

public lemma Valid.horiz (h : V.Valid K η) {z z' w : ℂ}
    (hz : 0 < z.im) (hz' : 0 < z'.im) (hw : 0 < w.im) :
    (V.P.price (pos z w)).Close (V.P.price (pos z' w))
      (K.D / min z.im z'.im * ‖z'-z‖) := by
  let x := pos 0 w
  let y : Bool → ℝ := fun i => if i then 1 else 0
  have hx : x ∈ (orthant Bool).ctube := orthant_ctube.mpr (by
    rintro (_|_)
    · exact hw.le
    · simp [x, pos])
  have hy : (orthant Bool).NN y := orthant_nn.mpr (by rintro (_|_) <;> simp [y])
  have hp : (orthant Bool).Pos (im x + y) := orthant_pos.mpr (by
    rintro (_|_)
    · change 0 < w.im + 0; simpa
    · change 0 < (0 : ℂ).im + 1; simp)
  have r := (h.bench.slice_initial hx hy hp).toVertical
    (h.bench.slice_poly hx hy hp).isPolyOn (Nat.cast_nonneg _)
  have e (a : ℂ) : pos a w = x + a • rc y := by
    funext i
    change _ = x i + a * y i
    cases i <;> simp [x, y, pos]
  rw [e, e]
  exact r.close hz hz'

structure Near (d : ℝ) (f g : Fare) : Prop where
  mass : dist g.m f.m ≤ (Real.exp d - 1) * f.m
  charge : dist g.Z f.Z ≤ (Real.exp d - 1) * f.m
  r (p) : dist (g.r p) (f.r p) ≤ 2 * ((Real.exp d - 1) * (Real.exp d * f.m))

lemma near_price {C : TriCat.{0}} {P Q : Price C} {d : ℝ}
    (c : P.Close Q d) (hd : d ≤ 1) (X : C) :
    Near d (P.fare X) (Q.fare X) where
  mass := c.abs_mass X
  charge := by rw [dist_eq_norm]; exact c.error X
  r p := c.abs_r hd p X

lemma near_limit {I : Type} {l : Filter I} [l.NeBot] {f g : I → Fare} {x y : Fare} {d : ℝ}
    (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 y)) (h : ∀ᶠ i in l, Near d (f i) (g i)) :
    Near d x y where
  mass := le_of_tendsto_of_tendsto (hg.fare_m.dist hf.fare_m)
    (hf.fare_m.const_mul _) (h.mono fun _ e => e.mass)
  charge := le_of_tendsto_of_tendsto (hg.fare_Z.dist hf.fare_Z)
    (hf.fare_m.const_mul _) (h.mono fun _ e => e.charge)
  r p := le_of_tendsto_of_tendsto ((hg.fare_r p).dist (hf.fare_r p))
    (((hf.fare_m.const_mul _).const_mul _).const_mul _) (h.mono fun _ e => e.r p)

lemma tendsto_near {I : Type} {l : Filter I} {f g : I → Fare} {x : Fare} {d : I → ℝ}
    (hf : Tendsto f l (𝓝 x)) (hd : Tendsto d l (𝓝 0))
    (h : ∀ᶠ i in l, Near (d i) (f i) (g i)) :
    Tendsto g l (𝓝 x) := by
  have e : Tendsto (fun i => (Real.exp (d i) - 1) * (f i).m) l (𝓝 0) := by
    simpa using (hd.rexp.sub_const 1).mul hf.fare_m
  refine Fare.tendsto_mk (hf.fare_m.congr_dist ?_) (hf.fare_Z.congr_dist ?_)
    (fun p => (hf.fare_r p).congr_dist ?_)
  · refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ e
    exact h.mono fun _ b => (dist_comm _ _).trans_le b.mass
  · refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ e
    exact h.mono fun _ b => (dist_comm _ _).trans_le b.charge
  · refine squeeze_zero' (.of_forall fun _ => dist_nonneg) (h.mono fun _ b =>
      (dist_comm _ _).trans_le (b.r p)) ?_
    simpa using ((hd.rexp.sub_const 1).mul (hd.rexp.mul hf.fare_m)).const_mul 2

public lemma Tiny.on_axis (h : V.Valid K η) {C : DGCat.{0}} {G : Enh C V.C}
    {f : Hear C} {vol : ℝ} (tiny : V.Tiny K vol G f) (hv : 0 < vol)
    {z : ℂ} (hz : 0 < z.im) (X : C.Obj) :
    Tendsto (fun a : ℚ => ((a:ℝ)^K.d)⁻¹ • V.fare z (-a) (G.ob X))
      (𝓝[>] (0:ℚ)) (𝓝 (vol • f z X)) := by
  obtain ⟨L,e⟩ := tiny
  let l := 𝓝[>] (0:ℚ)
  let w (a : ℚ) : ℂ := z + ↑(L * a)
  let d a := K.D / z.im * ‖z - w a‖
  have shift : Tendsto (fun a : ℚ => ((a:ℝ)^K.d)⁻¹ • V.fare (w a) (-a) (G.ob X))
      l (𝓝 (vol • f z X)) := by
    refine ((e z hz X).const_smul vol).congr fun a => ?_
    rw [smul_smul, mul_inv, ← mul_assoc, mul_inv_cancel₀ hv.ne', one_mul]
  have small : Tendsto d l (𝓝 0) := by
    have c : Continuous d := by unfold d w; fun_prop
    simpa [d,w] using (c.tendsto 0).mono_left (nhdsWithin_le_nhds : l ≤ _)
  refine tendsto_near shift small ?_
  filter_upwards [self_mem_nhdsWithin,
    small.eventually (ge_mem_nhds zero_lt_one)] with a (ha : 0 < a) (da : d a ≤ 1)
  have ew : (w a).im = z.im := by simp [w]
  have hw : 0 < (w a).im := ew.symm ▸ hz
  have k : 0 < ((a:ℝ)^K.d)⁻¹ := by positivity
  rw [← Complex.ofReal_ratCast]
  refine near_limit ((h.edge_limit hw a (G.ob X)).const_smul _)
    ((h.edge_limit hz a (G.ob X)).const_smul _) ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have c := h.horiz hw hz (w := ⟨-a,y⟩) hy
  rw [ew, min_self] at c
  rw [← fare_scale _ k, ← fare_scale _ k]
  exact near_price (c.scale k _) da _

end OAI.NumberTheory.Langlands.LatticeModifications.Peak.Podium
