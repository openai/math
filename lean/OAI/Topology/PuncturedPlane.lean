import Mathlib.Analysis.Complex.Basic
import OAI.Topology.VanKampen.StarCover

/-!
Slitting the complex plane above and below each real puncture gives an open cover with contractible
pieces and contractible overlap components.
-/

namespace OAI.Topology

open VanKampen
open scoped VanKampen unitInterval Function
open Set

noncomputable section

abbrev Subspaces.restrictSet {X : Type*} (s t : Set X) : Set t := (Subtype.val : t → X) ⁻¹' s

def Subspaces.restrictSetHomeomorph {X : Type*} [TopologicalSpace X] {s t : Set X} (h : s ⊆ t) :
    Subspaces.restrictSet s t ≃ₜ s where
  toFun x := ⟨x.val.val, x.property⟩
  invFun x := ⟨⟨x.val, h x.property⟩, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[fun_prop]
theorem Subspaces.continuous_complex_mk {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f)
    (hg : Continuous g) : Continuous (fun x => Complex.mk (f x) (g x)) := by
  have e : (fun x => Complex.mk (f x) (g x)) = fun x => (f x : ℂ)+(g x : ℂ)*Complex.I :=
    funext fun x => Complex.ext (by simp) (by simp)
  rw [e]; fun_prop

/-- An ordered set of real punctures. -/
abbrev PuncturedPlane.Punctures (n : ℕ) := Fin n ↪o ℝ

namespace PuncturedPlane.Punctures
variable {n : ℕ} (p : Punctures n)

def complement : Set ℂ := {z | ∀ i, z ≠ (p i : ℂ)}

abbrev Plane := p.complement

variable {p}

inductive HalfPlane
| upper | lower
namespace HalfPlane

def sign : HalfPlane → ℝ | upper => 1 | lower => -1

def signedHeight (a : HalfPlane) (z : ℂ) : ℝ := a.sign * z.im

end HalfPlane
open HalfPlane

def slitPlane (p : Punctures n) (a : HalfPlane) : Set ℂ := {z | ∀ i, z.re = p i → 0 < a.signedHeight z}

lemma slitPlane_subset_complement {a} : p.slitPlane a ⊆ p.complement := by
  intro z h i e; subst z; simpa [signedHeight] using h i rfl

def slit (p : Punctures n) (a : HalfPlane) : Set p.Plane :=
  Subspaces.restrictSet (p.slitPlane a) p.complement

section

private def horizontalLine (a : HalfPlane) (x : ℝ) : p.slitPlane a :=
  ⟨Complex.mk x a.sign, fun i _ => by cases a <;> simp [signedHeight, sign]⟩

private theorem interpolate_pos (t : I) {b : ℝ} (h : 0 < b) : 0 < (t : ℝ) + (1 - (t : ℝ)) * b := by
  have := t.property.1
  have := t.property.2
  rcases eq_or_lt_of_le (show 0 ≤ (t : ℝ) from t.property.1) with e|e
  · simpa [← e]
  exact add_pos_of_pos_of_nonneg e (mul_nonneg (sub_nonneg.mpr t.property.2) h.le)

private def deformToLine (a : HalfPlane) (t : I) (x : p.slitPlane a) : p.slitPlane a :=
  ⟨⟨x.val.re, (t : ℝ)*a.sign+(1-(t : ℝ))*x.val.im⟩, fun i h => by
    have e : 0 < a.sign*x.val.im := x.property i h
    change 0 < a.sign*((t : ℝ)*a.sign+(1-(t : ℝ))*x.val.im)
    convert interpolate_pos t e using 1
    cases a <;> dsimp only [sign] <;> ring⟩

instance contractible_slitPlane (a : HalfPlane) : ContractibleSpace (p.slitPlane a) := by
  let f : C(p.slitPlane a, p.slitPlane a) := ⟨fun x => horizontalLine a x.val.re, by unfold horizontalLine; fun_prop⟩
  refine (contractible_iff_id_nullhomotopic _).mpr ⟨horizontalLine a 0,
      ⟨ContinuousMap.Homotopy.trans
    (f₁ := f) ?_ ?_⟩⟩
  · refine ⟨⟨fun x => deformToLine a x.1 x.2, ?_⟩, fun x => Subtype.ext ?_, fun x => Subtype.ext ?_⟩
    · unfold deformToLine; fun_prop
    · apply Complex.ext <;> simp [deformToLine]
    · apply Complex.ext <;> simp [deformToLine, f, horizontalLine]
  · refine ⟨⟨fun x => horizontalLine a ((1-(x.1 : ℝ))*x.2.val.re), by unfold horizontalLine; fun_prop⟩,
      fun x => Subtype.ext ?_, fun x => Subtype.ext ?_⟩
    · apply Complex.ext <;> simp [f, horizontalLine]
    · apply Complex.ext <;> simp [horizontalLine]

end

instance contractible_slit (a : HalfPlane) : ContractibleSpace (p.slit a) :=
  (Subspaces.restrictSetHomeomorph (@slitPlane_subset_complement n p a)).contractibleSpace_iff.mpr
    inferInstance

def InGap (i : Fin (n+1)) (x : ℝ) := ∀ j, if j.val < i.val then p j < x else x < p j

def strip (i : Fin (n+1)) : Set ℂ := {z | p.InGap i z.re}

def gap (i : Fin (n+1)) : Set p.Plane := Subspaces.restrictSet (p.strip i) p.complement

lemma ne_puncture {i x} (h : p.InGap i x) (j) : x ≠ p j := by
  have e := h j; split_ifs at e
  exacts [e.ne', e.ne]

lemma strip_subset_slitPlane {i} (a : HalfPlane) : p.strip i ⊆ p.slitPlane a :=
  fun _ h j k => (ne_puncture h j k).elim

lemma strip_subset_complement {i} : p.strip i ⊆ p.complement :=
  (strip_subset_slitPlane upper).trans slitPlane_subset_complement

lemma exists_point_inGap (i : Fin (n+1)) : ∃ x, p.InGap i x := by
  cases n with
  | zero => exact ⟨0,fun i => i.elim0⟩
  | succ n =>
    by_cases h₀ : i.val = 0
    · refine ⟨p 0 - 1, fun j => ?_⟩; rw [h₀, ite_eq_right (by omega)]; exact lt_of_lt_of_le
        (sub_one_lt _) (p.monotone (Fin.zero_le _))
    by_cases hn : i.val = n+1
    · refine ⟨p (Fin.last n) + 1, fun j => ?_⟩; rw [hn, ite_eq_left j.isLt]; exact lt_of_le_of_lt
        (p.monotone (Fin.le_last _)) (lt_add_one _)
    let l : Fin (n+1) := ⟨i.val-1, by omega⟩; let r : Fin (n+1) := ⟨i.val, by omega⟩
    obtain ⟨x, hx, vx⟩ := exists_between (p.strictMono (show l < r by change i.val-1 < i.val; omega))
    refine ⟨x, fun j => ?_⟩; split_ifs with a
    · exact lt_of_le_of_lt (p.monotone (by change j.val ≤ i.val-1; omega)) hx
    exact vx.trans_le (p.monotone (by change i.val ≤ j.val; omega))

variable (p)

def gapCenter (i : Fin (n+1)) : ℝ := (exists_point_inGap (p := p) i).choose

lemma gapCenter_mem (i) : p.InGap i (p.gapCenter i) := (exists_point_inGap i).choose_spec

variable {p}

def ofReal {i : Fin (n+1)} (x : ℝ) (hx : p.InGap i x) : p.Plane :=
  ⟨(x : ℂ), strip_subset_complement (by exact hx)⟩

lemma ofReal_mem_gap {i : Fin (n+1)} (x : ℝ) (hx : p.InGap i x) : ofReal x hx ∈ p.gap i := hx

variable (p)

def basepoint (i : Fin (n+1)) := ofReal (p.gapCenter i) (p.gapCenter_mem i)

lemma basepoint_mem_gap (i) : p.basepoint i ∈ p.gap i := ofReal_mem_gap _ _

lemma convex_strip (i) : Convex ℝ (p.strip i) := by
  unfold strip InGap
  rw [ofPred_forall]; refine convex_iInter fun j => ?_
  split_ifs
  · exact convex_halfSpace_gt Complex.reCLM.toLinearMap.isLinear _
  · exact convex_halfSpace_lt Complex.reCLM.toLinearMap.isLinear _

instance contractible_gap (i : Fin (n+1)) : ContractibleSpace (p.gap i) :=
  (Subspaces.restrictSetHomeomorph (@strip_subset_complement _ p i)).contractibleSpace_iff.mpr
    ((p.convex_strip i).contractibleSpace ⟨_, p.basepoint_mem_gap i⟩)

end PuncturedPlane.Punctures
end

end OAI.Topology
