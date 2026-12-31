module

public import OAI.NumberTheory.Langlands.Profile.OpenStep
public import OAI.NumberTheory.Langlands.FundamentalCurve.Rect
import OAI.NumberTheory.Langlands.Profile.Weight
import OAI.NumberTheory.Langlands.Profile.Mass

/-! Real open intervals and their profiles on a trivial group. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand
open TimeGroup Multiplicative Set _root_.MeasureTheory
open scoped NNReal

structure Zone where
  l : ℝ
  r : ℝ
  lt : l < r

namespace Zone

def span (I : Zone) := I.r - I.l
lemma pos (I : Zone) : 0 < I.span := sub_pos.mpr I.lt

def Shift (z : ℝ) (J I : Zone) : Prop :=
  ∀ t ∈ Ioo J.l J.r, z + t ∈ Ioo I.l I.r

def plus (I : Zone) (x : ℝ) : Zone :=
  ⟨I.l + x, I.r + x, by gcongr; exact I.lt⟩

variable (G : Type) [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [Subsingleton G]
    (I : Zone)

def bar (s : ℝ) : Profile G := Profile.openLeg I.l I.r 1 s

variable {G} {s t : ℝ}

lemma bar_eq (hs : 0 ≤ s) (z : TimeGroup G) :
    I.bar G s z = if z.1.toAdd ∈ Ioo I.l I.r then s else 0 := by
  rw [bar, Profile.coe_openLeg]
  simp only [Set.indicator, Profile.legSet, mem_prod, mem_singleton_iff, mem_preimage,
    show z.2 = 1 from Subsingleton.elim .., and_true, max_eq_left hs]

variable (G)

lemma mass (hs : 0 ≤ s) : (I.bar G s).mass = s * I.span := by
  rw [bar, Profile.mass_openLeg, max_eq_left hs, max_eq_left (sub_nonneg.mpr I.lt.le),
    show ({1} : Set G) = univ from eq_univ_iff_forall.mpr fun _ => Subsingleton.elim ..]
  simp [mul_comm, span]

lemma zero : I.bar G 0 = 0 := by
  ext z
  simp [bar_eq I (s := 0) le_rfl]

lemma step (hs : 0 ≤ s) : (I.bar G s).OpenStep := by
  rcases hs.eq_or_lt with e|p
  · rw [← e, zero]
    exact .zero
  exact .leg I.lt p

lemma add (hs : 0 ≤ s) (ht : 0 ≤ t) : I.bar G (s+t) = I.bar G s + I.bar G t := by
  ext z
  rw [bar_eq I (add_nonneg hs ht), Profile.add_apply, bar_eq I hs, bar_eq I ht]
  split <;> simp

lemma multiple (c : ℝ≥0) : I.bar G c = c • I.bar G 1 := by
  ext z
  rw [bar_eq I c.coe_nonneg, Profile.smul_apply, bar_eq I zero_le_one]
  split <;> simp

lemma right (hs : 0 ≤ s) (z : TimeGroup G) : (I.bar G s).right z = (I.plus z.1.toAdd).bar G s := by
  ext x
  rw [Profile.right_apply, bar_eq I hs, bar_eq _ hs]
  simp [plus, ← sub_eq_add_neg, sub_lt_iff_lt_add, lt_sub_iff_add_lt]

lemma support (hs : 0 < s) (z : TimeGroup G) :
    z ∈ tsupport (I.bar G s) ↔ z.1.toAdd ∈ Icc I.l I.r := by
  rw [bar, Profile.tsupport_openLeg I.lt hs, mem_prod, mem_singleton_iff,
    and_iff_left (Subsingleton.elim ..)]
  rfl

lemma moment (hs : 0 ≤ s) (hr : I.r ≤ 0) : (I.bar G s).moment ≤ (I.bar G s).mass := by
  rw [Profile.moment_eq_mass_weight]
  apply Profile.mass_le_mass
  intro z
  rw [Profile.weight_apply, one_mul, bar_eq I hs]
  split
  · rename_i hz
    exact mul_le_of_le_one_left hs (Real.exp_le_one_iff.mpr (hz.2.le.trans hr))
  · simp

open Filter Topology

lemma far (C : Zone) (hs : 0 < s) (ht : 0 < t) :
    ∃ z, Disjoint (tsupport ((I.bar G s).right z)) (tsupport (C.bar G t)) := by
  let z : TimeGroup G := (ofAdd (C.r - I.l + 1),1)
  refine ⟨z, Set.disjoint_left.mpr fun x hx k => ?_⟩
  rw [right _ _ hs.le, support _ _ hs] at hx
  rw [support _ _ ht] at k
  have e := hx.1.trans k.2
  change I.l + (C.r - I.l + 1) ≤ C.r at e
  linarith

/-- Slightly enlarge the bar, to the left and up, and choose a tiny
negative interval and height for the other, to make all required
translated second rectangles. -/
lemma slightly {w} (hs : 0 < s) (hw : s * I.span < w) :
    ∃ (C A : Zone) (b d : ℝ), 0 < b ∧ 0 < d ∧ A.r ≤ 0 ∧
      (C.bar G b).mass < w ∧
      ∀ (c : ℝ), 0 < c → c < d → ∀ (z : TimeGroup G) (J), Shift z.1.toAdd J I →
        SecondRect (J.bar G (z.scale * s)) ((A.bar G c).right z) (C.bar G b) := by
  have h : ∀ᶠ d in 𝓝 (0:ℝ), (d + s * Real.exp d) * (I.r - (I.l - d)) < w :=
    (show Continuous (fun d => (d + s * Real.exp d) * (I.r - (I.l - d))) from by fun_prop)
      |>.continuousAt |>.eventually (gt_mem_nhds (by simpa [span] using hw))
  obtain ⟨d,p,h⟩ := (frequently_gt_nhds (0:ℝ) |>.and_eventually h).exists
  let C : Zone := ⟨I.l-d,I.r, by linarith [I.lt]⟩
  let A : Zone := ⟨-d,0, by linarith⟩
  have hb : 0 < d + s * Real.exp d := by positivity
  refine ⟨C,A,_,d,hb,p,le_rfl,(C.mass G hb.le).trans_lt h,?_⟩
  intro c k ca z J shift u x
  rw [right _ _ k.le, bar_eq _ (mul_pos (scale_pos z) hs).le, bar_eq _ k.le, bar_eq _ hb.le]
  split
  · rename_i hx
    split
    · rename_i hu
      change u.1.toAdd ∈ Ioo (-d + z.1.toAdd) (0 + z.1.toAdd) at hu
      have hr := shift x.1.toAdd hx
      rw [Prod.fst_mul, toAdd_mul, ite_eq_left (show u.1.toAdd + x.1.toAdd ∈ Ioo (I.l-d) I.r from
        ⟨by linarith [hu.1,hr.1], by linarith [hu.2,hr.2]⟩)]
      intro _ _
      refine add_le_add ca.le ((div_le_iff₀ (scale_pos u)).mpr ?_)
      rw [mul_comm z.scale, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hs.le
      change Real.exp _ ≤ Real.exp _ * Real.exp _
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [hu.1])
    · simp
  · simp

end Zone
end OAI.NumberTheory.Langlands.FundamentalCurve.Strand
