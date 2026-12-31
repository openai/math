module

public import OAI.NumberTheory.Langlands.Price.Comparison
public import OAI.NumberTheory.Langlands.Probe.Angles
import OAI.NumberTheory.Langlands.Price.CompareBasic
import OAI.NumberTheory.Langlands.Price.Compare

/-!
# Two-axis slicing at temperatures on a fiber

Elementary fixed-slice limiting criterion. We exploit freedom to
split a parameter as a sum in every possible way. To control a
fixed-width slice at width `x`, choose decompositions with first summand
approaching `-x` almost horizontally. The angle losses for ge resp. low
shrink to zero by approaching from the right resp. left; the price of
the remaining parameter varies continuously. This controls strict as
well as closed phases when the functor is mass bounded and the origin
price regular.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Brine

open CategoryTheory Filter Topology Probe

variable {ι : Type} [Fintype ι] {d : ι → ℕ}
variable {C D : TriCat.{0}} {P : Price C}
    {V : (ι → ℂ) → Price D} {F : C ⥤ D}
    {ζ : ι → ℂ} {x : ι → ℝ}

structure Transmission (P : Price C) (Q : Price D) (F : C ⥤ D)
    (a b : ℝ) : Prop where
  ge {p X} : P.Ge p X → Q.Ge (p - a) (F.obj X)
  low {p X} : P.Low p X → Q.Low (p + b) (F.obj X)
  mass : ∃ K : ℝ, ∀ X, Q.mass (F.obj X) ≤ K * P.mass X

@[expose] def Splits (P : Price C) (V : (ι → ℂ) → Price D)
    (d : ι → ℕ) (ζ : ι → ℂ) (x : ι → ℝ) (F : C ⥤ D) : Prop :=
  ∀ α ∈ upper, ∀ β ∈ upper, α + β = ζ →
    Transmission P (V β) F (right d α x) (left d α x)

private lemma find_slope (d : ι → ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ (∑ i, (d i : ℝ) * c⁻¹) < ε := by
  let c := (dim d + 1 : ℝ) / ε
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c, hc, ?_⟩
  rw [← Finset.sum_mul, ← div_eq_mul_inv, div_lt_iff₀ hc]
  unfold c
  rw [mul_comm ε, div_mul_cancel₀ _ hε.ne']
  simp [dim]

variable (t : Splits P V d ζ x F)
    (hz : ζ ∈ upper) (hv : ContinuousOn V upper)
include t hz hv

private lemma toEdge (c : ℝ) {δ : ℝ} (δ₀ : 0 < δ) :
    ∃ α ∈ upper, (∀ i, x i + (α i).re = c * (α i).im) ∧
    Transmission P (V (fun i => ζ i + x i)) F
      (right d α x + δ) (left d α x + δ) := by
  let a (r : ℝ) (i : ι) : ℂ := ((c*r - x i : ℝ) : ℂ) + r * Complex.I
  let b (r : ℝ) := ζ - a r
  have hb : b 0 = fun i => ζ i + x i := by ext; simp [b, a]
  have h0 : b 0 ∈ upper := by
    rw [hb]
    exact fun i => by simpa using hz i
  have cont : Continuous b := by unfold b a; fun_prop
  have lim : Tendsto b (𝓝[>] 0) (𝓝 (b 0)) :=
    cont.continuousAt.continuousWithinAt
  have up : ∀ᶠ r in 𝓝[>] 0, b r ∈ upper := by
    change ∀ᶠ r in 𝓝[>] 0, ∀ i, 0 < (b r i).im
    rw [eventually_all]
    exact fun i =>
      (Complex.continuous_im.continuousAt.tendsto.comp
        (tendsto_pi_nhds.mp lim i)).eventually (lt_mem_nhds (h0 i))
  have vl := (hv _ h0).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨lim, up⟩)
  have close := vl.eventually ((V (b 0)).eventually_close δ₀)
  obtain ⟨r,hr,bur,v⟩ :=
    (Filter.Eventually.and (self_mem_nhdsWithin (s := Set.Ioi (0:ℝ))) (up.and close)).exists
  have aur : a r ∈ upper := fun i => by simpa [a] using hr
  have o := t _ aur _ bur (add_sub_cancel ..)
  rw [← hb]
  refine ⟨a r, aur, fun i => by simp [a], ?_, ?_, ?_⟩
  · intro p X h
    rw [← sub_sub]
    exact v.symm.disp.ge (o.ge h)
  · intro p X h
    rw [← add_assoc]
    exact v.symm.disp.low (o.low h)
  · obtain ⟨K,hK⟩ := o.mass
    exact ⟨Real.exp δ * K, fun X => by
      rw [mul_assoc]
      exact (v.mass' _).trans (mul_le_mul_of_nonneg_left (hK _) (by positivity))⟩

lemma strict (hp : P.Regular) (e : TriCat.Exact F) :
    P.Strict (V fun i => ζ i + x i) F 0 := by
  obtain ⟨_,_,_,bd⟩ := toEdge t hz hv 1 zero_lt_one
  obtain ⟨K,hK⟩ := bd.mass
  refine Price.Sends.strict_of_regular ?_ e hp hK
  constructor
  · intro p X high q hq
    have ep : 0 < (p - q) / 2 := by linarith
    obtain ⟨c,hc,small⟩ := find_slope d ep
    obtain ⟨α,hα,ang,s⟩ := toEdge t hz hv c ep
    have est : right d α x < (p - q) / 2 :=
      lt_of_le_of_lt (Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (angle_far (hα i) hc (ang i).ge) (by positivity)) small
    exact s.ge high (by linarith)
  · intro p X low
    apply Price.low_of_forall
    intro q hq
    have ep : 0 < (q - p) / 2 := by linarith
    obtain ⟨c,hc,small⟩ := find_slope d ep
    obtain ⟨α,hα,ang,s⟩ := toEdge t hz hv (-c) ep
    have est : left d α x < (q - p) / 2 :=
      lt_of_le_of_lt (Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left
          (angle_far' (hα i) hc (by rw [ang, neg_mul])) (by positivity)) small
    exact (V _).low_mono (s.low low) (by linarith)

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Brine
