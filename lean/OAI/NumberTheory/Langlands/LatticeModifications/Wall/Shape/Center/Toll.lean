module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Depth
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneAct

/-!
# Depth fee with labels

`toll` is the depth at the indicated label-set, with a common depth cap.
For arbitrary labels (no plaques required). The set may be empty.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center

open MulOpposite

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
  (c : S.Center) (C : Scene S F) (t : Tag R.p F.K) (h : ∀ j, C.tag j = t)
  {L : Type*} [MulAction R.JAllᵐᵒᵖ L] (A : Set L)

def toll (D : ℝ) (x : C.Strings) (l : L) : ℝ :=
  sSup (insert 0 ((fun j : R.JAll => c.depth C t h D (j⁻¹ • x)) '' {j | op j • l ∈ A}))

variable {D y : ℝ} {x : C.Strings} {l : L}

lemma toll_le_iff :
    c.toll C t h A D x l ≤ y ↔
      0 ≤ y ∧ ∀ j : R.JAll, op j • l ∈ A → c.depth C t h D (j⁻¹ • x) ≤ y := by
  unfold toll
  rw [csSup_le_iff]
  · simp
  · refine ⟨max 0 D, ?_⟩
    rintro _ (rfl | ⟨j,_,rfl⟩)
    · exact le_max_left ..
    · exact (c.depth_le C t h).trans (le_max_right ..)
  · exact ⟨0,.inl rfl⟩


lemma toll_nonneg : 0 ≤ c.toll C t h A D x l :=
  ((c.toll_le_iff C t h A).mp le_rfl).1

lemma toll_le (hD : 0 ≤ D) : c.toll C t h A D x l ≤ D :=
  (c.toll_le_iff C t h A).mpr ⟨hD, fun _ _ => c.depth_le C t h⟩

variable (D x l)

lemma toll_smul (g : R.JAll) :
    c.toll C t h A D x (op g • l) = c.toll C t h A D (g • x) l := by
  apply eq_of_forall_ge_iff
  intro y
  rw [toll_le_iff,toll_le_iff]
  congr! 1
  constructor
  · intro H j h'
    have eq : op (g⁻¹ * j) • op g • l ∈ A := by simpa [← mul_smul] using h'
    simpa [mul_smul] using H _ eq
  · intro H j h'
    have eq : op (g * j) • l ∈ A := by simpa [mul_smul] using h'
    simpa [← mul_smul,mul_assoc] using H _ eq

lemma toll_preimage {K : Type*} [MulAction R.JAllᵐᵒᵖ K] (f : K → L)
    (hf : ∀ (g : R.JAllᵐᵒᵖ) k, f (g • k) = g • f k) (k : K) :
    c.toll C t h (f ⁻¹' A) D x k = c.toll C t h A D x (f k) := by
  apply eq_of_forall_ge_iff
  intro y
  simp only [toll_le_iff,Set.mem_preimage,hf]

variable {x}

lemma toll_congr {z : C.Strings} (hxz : C.Near (.const D) x z) :
    c.toll C t h A D x l = c.toll C t h A D z l := by
  unfold toll
  rw [show (fun j : R.JAll => c.depth C t h D (j⁻¹ • x)) =
           (fun j => c.depth C t h D (j⁻¹ • z)) from
    funext fun j => c.depth_congr C t h (hxz.smul _)]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
