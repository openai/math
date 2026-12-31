module

public import OAI.NumberTheory.Langlands.Witt.WB
public import OAI.NumberTheory.Langlands.Witt.Frame

import OAI.ArithmeticGeometry.Langlands.DeepComplete
import Mathlib.Analysis.Normed.Module.Completion

/-!
# Meromorphic completion of the frame ring

We define this as the completion of `Bounded` for the supremum norm.
We show its unit ball is canonically `Frame`.
-/

noncomputable section
universe u
namespace OAI.NumberTheory.Langlands.Witt
open scoped Bounded.SupNorm

variable {p : ℕ} [Fact p.Prime]
variable {R : Type u} [NormedCommRing R] [IsUltrametricDist R] [NormOneClass R]
  [NormPowClass R] [CharP R p] [PerfectRing R p]

local notation "L" => Laurent p (unitBall R)
local notation "J" => Laurent.bracket p R
local notation "A" => WittVector p (unitBall R)
local notation "F" => Frame p R
local notation "I" => Frame.ideal p R
local notation "B" => Bounded p R

@[expose] public section
section
variable (p R)

/-- Meromorphic frame completion data. -/
structure MFModel where
  Carrier : Type u
  [ring : NormedCommRing Carrier]
  [complete : CompleteSpace Carrier]
  incl : B →+* Carrier
  iso : Isometry incl
  dense : DenseRange incl

open UniformSpace in
opaque mfModel : MFModel p R := {
  Carrier := Completion B
  incl := Completion.coeRingHom
  iso := Completion.coe_isometry
  dense := Completion.denseRange_coe
}

/-- Meromorphic frame completion. -/
def MF := (mfModel p R).Carrier

end
namespace MF

open ArithmeticGeometry.Langlands

instance : NormedCommRing (MF p R) := (mfModel p R).ring

instance : CompleteSpace (MF p R) := (mfModel p R).complete

instance : Algebra B (MF p R) := RingHom.toAlgebra (mfModel p R).incl

/-- Inclusion of bounded Laurent vectors. -/
abbrev ofBounded : B →+* MF p R := algebraMap _ _

lemma isometry_ofBounded : Isometry (ofBounded : B →+* MF p R) := (mfModel p R).iso

lemma denseRange_ofBounded : DenseRange (ofBounded : B →+* MF p R) := (mfModel p R).dense

@[simp] lemma norm_ofBounded (x : B) : ‖ofBounded x‖ = ‖x‖ := by
  simpa using isometry_ofBounded.dist_eq x 0

lemma ofBounded_injective : Function.Injective (ofBounded : B →+* MF p R) :=
  isometry_ofBounded.injective

instance : NormOneClass (MF p R) :=
  ⟨by simpa using norm_ofBounded (1 : B)⟩

instance : Nontrivial (MF p R) := NormOneClass.nontrivial

instance : IsUltrametricDist (MF p R) := by
  apply IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
  intro x y; refine denseRange_ofBounded.induction_on₂ ?_ ?_ x y
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · intro x y; rw [← map_add, norm_ofBounded, norm_ofBounded, norm_ofBounded]
    exact IsUltrametricDist.norm_add_le_max _ _

instance : NormPowClass (MF p R) where
  norm_pow_eq x n := by
    induction x using denseRange_ofBounded.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih x => rw [← map_pow, norm_ofBounded, norm_ofBounded, norm_pow_eq]

instance [NormMulClass R] : NormMulClass (MF p R) where
  norm_mul := by
    intro x y; refine denseRange_ofBounded.induction_on₂ ?_ ?_ x y
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · intro x y; rw [← map_mul, norm_ofBounded, norm_ofBounded, norm_ofBounded, norm_mul]

instance : Algebra (WB p R) (MF p R) :=
  (ofBounded.comp WB.toBounded).toAlgebra

instance : IsScalarTower (WB p R) B (MF p R) :=
  .of_algebraMap_eq' rfl

/-- Inclusion of integral bounded vectors. -/
abbrev ofWB : WB p R →+* MF p R := algebraMap _ _

lemma ofWB_eq (x : WB p R) : ofWB x = ofBounded x.toBounded := rfl

@[simp] lemma norm_ofWB (x : WB p R) : ‖ofWB x‖ = ‖x‖ := by simp [ofWB_eq]

lemma isometry_ofWB : Isometry (ofWB : WB p R →+* MF p R) :=
  isometry_ofBounded.comp WB.isometry_toBounded

lemma ofWB_injective : Function.Injective (ofWB : WB p R →+* MF p R) :=
  isometry_ofWB.injective

variable (p) in
/-- Teichmüller lift. -/
def teich : R →*₀ MF p R := ofBounded.toMonoidWithZeroHom.comp (Bounded.teich p)

@[simp] lemma ofBounded_teich (x : R) :
    ofBounded (Bounded.teich p x) = teich p x := rfl

@[simp] lemma ofWB_teich (x : R) : ofWB (WB.teich p x) = teich p x := by simp [ofWB_eq]

@[simp] lemma norm_teich (x : R) : ‖teich p x‖ = ‖x‖ := by
  rw [← ofBounded_teich, norm_ofBounded, Bounded.norm_teich]

instance : Algebra L (MF p R) := (ofBounded.comp Bounded.of).toAlgebra

instance : IsScalarTower L B (MF p R) := .of_algebraMap_eq' rfl

local notation "j" => algebraMap L (MF p R)

lemma laurent_eq (a : L) : j a = ofBounded (Bounded.of a) := rfl

lemma deep_laurent (a : L) (s : ℝ) : Deep p (j a) s ↔ Frame.eval s (Frame.of a) = 0 := by
  rw [← Frame.mem_ideal, Frame.of_mem_ideal, Laurent.mem_bracket, laurent_eq, Deep,
    norm_ofBounded, Bounded.norm_le]
  simp only [Bounded.digit_of]; rfl

lemma deep_zero_laurent (a : L) : Deep p (j a) 0 := by
  rw [deep_zero_iff, laurent_eq, norm_ofBounded]
  exact Bounded.norm_of_le_one _

lemma deep_sub_laurent {a b : L} {s : ℝ} :
    Deep p (j a - j b) s ↔ Frame.eval s (Frame.of a) = Frame.eval s (Frame.of b) := by
  rw [← map_sub, deep_laurent, map_sub, map_sub, sub_eq_zero]

lemma exists_frameHom :
    ∃ f : F →+* MF p R, ∀ x a s, Frame.eval s x = Frame.eval s (Frame.of a) →
      Deep p (f x - j a) s := by
  have ha (x : F) (s : ℝ) : ∃ a, Frame.eval s x = Frame.eval s (Frame.of a) := by
    simpa only [Frame.sub_mem_ideal] using x.approx s
  have h (x : F) : ∃ y, ∀ a s, Frame.eval s x = Frame.eval s (Frame.of a) →
      Deep p (y - j a) s := by
    choose a h using ha x
    obtain ⟨y,hy⟩ := complete_deep (p := p) (fun s => j (a s)) (by
      intro s t hst
      rw [deep_sub_laurent, ← h s, ← Frame.factor_eval hst, ← h t, Frame.factor_eval hst])
    exact ⟨y, fun b s hb => (hy s).trans <| deep_sub_laurent.mpr ((h s).symm.trans hb)⟩
  choose f hf using h
  have hf0 (x : F) : Deep p (f x) 0 := by
    obtain ⟨a,ha⟩ := ha x 0
    simpa only [sub_add_cancel] using (hf x a 0 ha).add (deep_zero_laurent a)
  refine ⟨⟨⟨⟨f, ?_⟩, ?_⟩, ?_, ?_⟩, hf⟩
  · apply sub_eq_zero.mp; apply eq_zero_of_forall_deep (p := p)
    intro s; simpa using hf 1 1 s (by simp)
  · intro x y; apply sub_eq_zero.mp; apply eq_zero_of_forall_deep (p := p); intro s
    change Deep p (f (x*y) - f x * f y) s
    obtain ⟨a,ha'⟩ := ha x s
    obtain ⟨b,hb⟩ := ha y s
    refine (hf _ (a*b) s (by rw [map_mul, map_mul, map_mul, ha', hb])).trans (Deep.symm ?_)
    rw [map_mul j, show f x * f y - j a * j b =
      (f x - j a) * f y + j a * (f y - j b) by rw [sub_mul, mul_sub, sub_add_sub_cancel]]
    exact ((hf x _ _ ha').mul_of_zero (hf0 y)).add
      ((deep_zero_laurent a).mul_of_zero_left (hf y _ _ hb))
  · apply eq_zero_of_forall_deep (p := p)
    intro s; change Deep p (f 0) s; simpa using hf 0 0 s (by simp)
  · intro x y; apply sub_eq_zero.mp; apply eq_zero_of_forall_deep (p := p); intro s
    change Deep p (f (x+y) - (f x + f y)) s
    obtain ⟨a,ha'⟩ := ha x s
    obtain ⟨b,hb⟩ := ha y s
    refine (hf _ (a+b) s (by rw [map_add, map_add, map_add, ha', hb])).trans (Deep.symm ?_)
    rw [map_add j, add_sub_add_comm]
    exact (hf x _ _ ha').add (hf y _ _ hb)

instance : Algebra F (MF p R) := exists_frameHom.choose.toAlgebra

/-- Inclusion of the frame ring, identifying it with the unit ball. -/
abbrev of : F →+* MF p R := algebraMap _ _

lemma approx_of {x : F} {a : L} {s : ℝ} (h : x - Frame.of a ∈ I s) :
    Deep p (of x - j a) s :=
  exists_frameHom.choose_spec x a s (Frame.sub_mem_ideal.mp h)

lemma of_of (a : L) : of (Frame.of a) = ofBounded (Bounded.of a) := by
  rw [← laurent_eq, ← sub_eq_zero]
  apply eq_zero_of_forall_deep (p := p)
  exact fun s => approx_of (by simp)

instance : IsScalarTower L F (MF p R) :=
  .of_algebraMap_eq fun a => (of_of a).symm

@[simp] lemma deep_of {x : F} {s : ℝ} : Deep p (of x) s ↔ x ∈ I s := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := x.approx s
    rw [Frame.mem_ideal, Frame.sub_mem_ideal.mp ha, ← deep_laurent]
    simpa only [sub_sub_cancel] using h.sub (approx_of ha)
  · intro h
    simpa using approx_of (x := x) (a := 0) (s := s) (by simpa)

lemma norm_of_le_one (x : F) : ‖of x‖ ≤ 1 := by
  rw [← deep_zero_iff (p := p)]
  obtain ⟨a,ha⟩ := x.approx 0
  simpa only [sub_add_cancel] using (approx_of ha).add (deep_zero_laurent a)

lemma of_injective : Function.Injective (of : F →+* MF p R) := by
  intro x y h
  apply sub_eq_zero.mp; apply Frame.sep
  intro s
  rw [← deep_of, map_sub, h, sub_self]
  exact deep_zero

lemma norm_le_one_iff (x : MF p R) : ‖x‖ ≤ 1 ↔ ∃ y, of y = x := by
  constructor
  · intro h
    have ha (s : ℝ) : ∃ y, Deep p (x - of y) s := by
      obtain ⟨b,hb⟩ := denseRange_ofBounded.exists_dist_lt x (pRad_pos p (max s 0))
      rw [dist_eq_norm] at hb
      have hd : Deep p (x - ofBounded b) (max s 0) := hb.le
      have hd' := (deep_zero_iff.mpr h).sub (hd.mono (le_max_right _ _))
      rw [sub_sub_cancel, deep_zero_iff, norm_ofBounded, Bounded.norm_le_one_iff] at hd'
      obtain ⟨a,rfl⟩ := hd'
      exact ⟨Frame.of a, by rw [of_of]; exact hd.mono (le_max_left _ _)⟩
    choose a ha using ha
    obtain ⟨y,hy⟩ := Frame.complete a (by
      intro s t hst
      rw [← deep_of, map_sub]; exact ((ha t).symm.mono hst).trans (ha s))
    refine ⟨y, sub_eq_zero.mp (eq_zero_of_forall_deep (p := p) fun s => ?_)⟩
    have := deep_of.mpr (hy s)
    rw [map_sub] at this; exact this.trans (ha s).symm
  · rintro ⟨y,rfl⟩; exact norm_of_le_one y

instance : Algebra A (MF p R) := (ofWB.comp WB.of).toAlgebra

instance : IsScalarTower A (WB p R) (MF p R) :=
  .of_algebraMap_eq' rfl

lemma of_algebraMap (x : A) : of (algebraMap A F x) = ofWB (WB.of x) := by
  rw [Frame.algebraMap_eq, of_of, ofWB_eq, WB.toBounded_of]

instance : IsScalarTower A F (MF p R) :=
  .of_algebraMap_eq fun x => (of_algebraMap x).symm

instance : IsScalarTower A L (MF p R) :=
  .of_algebraMap_eq fun x => (of_algebraMap x).symm.trans (of_of _)

instance : Algebra ℚ_[p] (MF p R) :=
  (ofBounded.comp (algebraMap ℚ_[p] B)).toAlgebra

instance : IsScalarTower ℚ_[p] B (MF p R) :=
  .of_algebraMap_eq' rfl
instance : IsScalarTower ℚ_[p] L (MF p R) :=
  .of_algebraMap_eq' rfl
instance : IsScalarTower ℚ_[p] F (MF p R) :=
  .of_algebraMap_eq fun _ => (of_of _).symm

end MF
end
end OAI.NumberTheory.Langlands.Witt
