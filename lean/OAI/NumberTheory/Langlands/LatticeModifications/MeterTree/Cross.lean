module

public import OAI.NumberTheory.Langlands.LatticeModifications.MeterTree.Scene
public import OAI.NumberTheory.Langlands.Fr.Present
import OAI.NumberTheory.Langlands.Witt.Adic

/-!
# A matrix criterion for a normal square
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.MeterTree

open Matrix _root_.WittVector

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "O" => unitBall (Tilt p (Cp p))
local notation "A" => AinfC p
local notation "R" => FrameC p
local notation "red" => (WittVector.constantCoeff : A →+* O)

lemma cols_post {X Y : Fr p ι} {a : ℚ} {m : Matrix ι ι A}
    (e : a • X.val = Y.val * m.map (algebraMap A R)) (x : ι → A) :
    a • Fr.cols X.val x = Fr.cols Y.val (m *ᵥ x) := by
  rw [Fr.cols_apply, Fr.cols_apply, ← smul_mulVec, e, ← mulVec_mulVec]
  exact congrArg _ (funext fun _ => ((algebraMap A R).map_mulVec _ _ _).symm)

def trimMat (p : ℕ) {B : Type*} [CommRing B] (i : ι) : Matrix ι ι B :=
  diagonal (fun j => if j = i then p else 1)

def Trims (i : ι) (X Y : Fr p ι) : Prop :=
  Y.val = X.val * trimMat p i


namespace Trims
variable {i j : ι} {X X' Y Y' : Fr p ι}

lemma cols (h : Trims i X X') (x : ι → A) :
    Fr.cols X'.val x = Fr.cols X.val (trimMat p i *ᵥ x) := by
  rw [← one_smul ℚ (Fr.cols _ _)]
  apply cols_post
  rw [one_smul, h]
  congr 1
  ext k l
  simp only [trimMat,map_apply,diagonal_apply,apply_ite (algebraMap A R),map_natCast,map_one,
    map_zero]

lemma red_zero (h : Trims i X X') (x : ι → A) :
    red (x i) = 0 ↔ Fr.cols X.val x ∈ columnsOf X' := by
  rw [← Witt.p_dvd]
  constructor
  · rintro ⟨y,e⟩
    refine ⟨fun j => if j = i then y else x j,?_⟩
    rw [h.cols]
    congr 1
    funext j
    by_cases a : j = i <;> simp [trimMat,mulVec_diagonal,a,e]
  · rintro ⟨y,e⟩
    rw [← Fr.cols_inj _ ((h.cols y).symm.trans e)]
    simp [trimMat,mulVec_diagonal]

private abbrev chart (X : Fr p ι) : (ι → A) ≃ₗ[A] columnsOf X :=
  LinearEquiv.ofInjective (Fr.cols _) (Fr.cols_inj _)

private def coord (i : ι) (X : Fr p ι) : columnsOf X →ₛₗ[red] (Fin 1 → O) where
  toFun x _ := red ((chart X).symm x i)
  map_add' _ _ := funext fun _ => by simp only [map_add,Pi.add_apply]
  map_smul' _ _ := funext fun _ => by simp only [map_smul,Pi.smul_apply,smul_eq_mul,map_mul]


private lemma at_chart (i : ι) (X : Fr p ι) (x : ι → A) (k : Fin 1) :
    coord i X (chart X x) k = red (x i) :=
  congrArg (fun y => red (y i)) ((chart X).symm_apply_apply x)

private def gallery (h : Trims i X X') : Gallery (columnsOf X) (columnsOf X') 1 where
  map := coord i X
  onto := by
    intro y
    refine ⟨chart X (fun _ => teichmuller p (y 0)), funext fun k => ?_⟩
    rw [at_chart, Subsingleton.elim k 0]
    exact teichmuller_coeff_zero p _
  le := by rintro _ ⟨x,rfl⟩; exact ⟨_, (h.cols x).symm⟩
  ker x := by
    obtain ⟨x,rfl⟩ := (chart X).surjective x
    simp only [funext_iff,Pi.zero_apply,at_chart,forall_const]
    exact h.red_zero x

/-- Matrix criterion. Inputs on the left and right trim the
corresponding output and input, respectively, by a diagonal p at
one coordinate. Shearing left input into right output has matrix
m, integral, with only one distinguished entry in its row mod p.
This price is the valuation of that entry. -/
lemma square (h : Trims i X X') (g : Trims j Y' Y)
    {a : ℚ} (m : Matrix ι ι A)
    (e : a • X.val = Y'.val * m.map (algebraMap A R))
    (row : ∀ k, k ≠ i → red (m j k) = 0) (pivot : red (m j i) ≠ 0) :
    Square a X Y X' Y' 1 (-Real.log ‖red (m j i)‖) := by
  have enter (x : columnsOf X) : a • x.val ∈ columnsOf Y' := by
    obtain ⟨x,rfl⟩ := (chart X).surjective x
    exact ⟨_,(cols_post e x).symm⟩
  refine ⟨enter,h.gallery,g.gallery,Matrix.of (fun _ _ => red (m j i)),?_, ?_, ?_⟩
  · intro x
    obtain ⟨x,rfl⟩ := (chart X).surjective x
    ext k : 1
    change (_ *ᵥ coord i X (chart X x)) k =
      coord j Y' ⟨_, enter (chart X x)⟩ k
    rw [show (⟨_,enter (chart X x)⟩ : columnsOf Y') = chart Y' (m *ᵥ x)
      from Subtype.ext (cols_post e x), at_chart]
    simp only [mulVec,dotProduct,of_apply,at_chart, Fin.sum_univ_one, map_sum,map_mul]
    symm; apply Finset.sum_eq_single i (fun t _ n => by rw [row t n,zero_mul]) (by simp)
  · simpa using pivot
  · simp

end Trims

end OAI.NumberTheory.Langlands.LatticeModifications.MeterTree

