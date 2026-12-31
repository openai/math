module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Roller
public import OAI.NumberTheory.Langlands.ScalarMove
import OAI.NumberTheory.Langlands.WeightMonodromy.WChip.Profiles
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Enlarge
import OAI.NumberTheory.Langlands.WeightMonodromy.GlassMove
import Mathlib.Tactic.Linarith

/-!
Analytic Witt letters act on cyclic cells by good graphs.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

open EN MT WChip Analysis.Langlands.Square Filter Topology

variable {p : ℕ} [Fact p.Prime] {I : Type} {R : Subalgebra (Cp p) (I → Cp p)}
  {τ : I → ℝ}

/-- Letter-wise criteria. -/
@[expose] public def Scroll (R : Subalgebra (Cp p) (I → Cp p))
    (τ : I → ℝ) (z : I → AinfC p) : Prop :=
  ∀ (k n : ℕ), let f (i) := Ball.proj p 1 (root p k ((z i).coeff n))
    Reads R τ f ∧ (f '' {i | 0 < τ i}).Finite

lemma Scroll.sample {z} (hz : Scroll R τ z) (k l : ℕ) :
    ∃ A : Sample p 1, (l + 2 : ℝ) * Real.log p ≤ A.width ∧
      ∃ b : I → Stack p l A,
        (∀ i, 0 < τ i → Stack.map p l A.embed (b i) = proj p l k (z i)) ∧
        ReadsStack R τ (fun i => Stack.map p l A.embed (b i)) := by
  let f (n : Fin l) (i) := Ball.proj p 1 (root p k ((z i).coeff n))
  obtain ⟨A,w,sub⟩ := Sample.large ((l + 2 : ℝ) * Real.log p)
    (Set.finite_iUnion (f := fun n => f n '' {i | 0 < τ i}) (fun n => (hz k n).2))
  let v (n : Fin l) (i) : A :=
    if h : 0 < τ i then ⟨f n i, sub _ (Set.mem_iUnion.mpr ⟨n,i,h,rfl⟩)⟩ else 0
  let b (i) := Stack.mk p (fun n => v n i)
  have e n i (h : 0 < τ i) : (Stack.map p l A.embed (b i)).coeff n = f n i := by
    rw [Stack.coeff_map]
    dsimp only [b]
    rw [Stack.coeff_mk]
    dsimp only [v]
    erw [dite_eq_left h]; rfl
  refine ⟨A,w,b,fun i hi => Stack.ext fun n => ?_,fun n => ?_⟩
  · rw [coeff_proj]; exact e n i hi
  · exact (hz k n).1.congr' (fun i hi => (e n i hi).symm)

lemma depth_shift (p : ℕ) [Fact p.Prime] (t s : ℝ) (l : ℕ) :
    ∃ k : ℕ,
      t * Real.exp (-(s + k * Real.log p)) * (p:ℝ)^l ≤ Real.log p / 2 := by
  have h := Real.log_pos (one_lt_p p)
  have a : Tendsto (fun k : ℕ => s + k * Real.log p) atTop atTop :=
    tendsto_atTop_add_const_left _ _
      (tendsto_natCast_atTop_atTop.atTop_mul_const' h)
  have b : Tendsto (fun k : ℕ => t * Real.exp (-(s + k * Real.log p)) * (p:ℝ)^l)
      atTop (𝓝 0) := by
    simpa using (((Real.tendsto_exp_neg_atTop_nhds_zero.comp a).const_mul t).mul_const ((p:ℝ)^l))
  exact (b.eventually (ge_mem_nhds (half_pos h))).exists

omit [Fact p.Prime] in
lemma shifted_flat {t} (ht : 0 ≤ t) {a} (ha : 0 ≤ a) (k : ℕ) (s : ℝ) :
    a • flat p (s + k * Real.log p) t = shiftTo p k (flat p s (a*t)) := by
  funext x
  rw [Pi.smul_apply, smul_eq_mul, shiftTo, Int.cast_natCast, slide]
  have e : x.2 - k * Real.log p ∈ shell p s ↔ x.2 ∈ shell p (s + k * Real.log p) := by
    simp only [shell,Set.mem_Ico, le_sub_iff_add_le, sub_lt_iff_lt_add]
    rw [add_right_comm s (Real.log p)]
  by_cases h : x.2 ∈ shell p (s + k * Real.log p)
  · rw [flat_apply _ h, flat_apply _ (e.mpr h), max_eq_right ht,
      max_eq_right (mul_nonneg ha ht)]
  · rw [flat_outside _ h,flat_outside _ (mt e.mp h),mul_zero]

variable [Env] [HeatGrade] [RollerAPI]
  {T : Thermal (Cp p)} {g : Geo finiteKit} [Control g] [Split g]
  (X : Input T g) (r : T.Rated)
  {J : JensenTest I} (j : JAction g J.h) (hj : X.Permute J R j)

include r hj in
public theorem Scroll.cyclic [(makeBank X).OK] [(makeOptic X).OK]
    {s} {C : WChip (makeBank X).geo p .base s} (realizes : C.Realizes (makeOptic X))
    {t} (ht : 0 ≤ t) (hτ : J.Scale τ) (w : Spin J.h) (hw : ∀ i, w.h i = τ i * t)
    {z} (hz : Scroll R τ z) (l : ℕ) :
    w.Moving (makeBank X).geo.socket j (fun i => C.act (Z p l) (z i)) := by
  obtain ⟨k,depth⟩ := depth_shift p t s l
  obtain ⟨A,width,b,hb,read⟩ := hz.sample k l
  let s' := s + k * Real.log p
  let mask := flat p s' t
  have hm := (valid_flat p s' t).toMask
  have top : TopLE mask t := by simpa only [max_eq_right ht] using (valid_flat p s' t).top
  have fit := (band_fit A ht depth hm top).1
  let f (i) := τ i • mask
  refine Realizes.move w j realizes z l k A b ?_ f ?_ ?_ ?_ ?_
  · intro i hi
    rw [hw] at hi
    exact hb i (pos_of_mul_pos_left hi ht)
  · intro i
    rw [hw]; exact shifted_flat ht (hτ.nonneg i) k s
  · intro i
    exact fit.dial ⟨hτ.nonneg i,hτ.le_one i⟩
  · intro i
    rw [max_eq_right (w.nn i),hw]
    exact top.smul (hτ.nonneg i)
  · intro e he
    exact RollerAPI.shear X r j hj hτ A l width ht depth hm top (.ofFinite (Z p l))
      (fun i => (AddMonoidHom.mulLeft (b i)).comp (scalar A l).toAddMonoidHom)
      (fun x => (read.mul (ReadsStack.const (Stack.map p l A.embed (scalar A l x)))).congr'
        (fun i _ => (map_mul ..).symm)) e he

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread
