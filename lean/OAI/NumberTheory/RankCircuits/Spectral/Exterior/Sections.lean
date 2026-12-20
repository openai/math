module

public import OAI.NumberTheory.RankCircuits.Spectral.Pencil
public import OAI.NumberTheory.RankCircuits.Spectral.Exterior.Tensors

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectral.Exterior

open EC Matrix

variable {ι : Type*} [Fintype ι]

/-- Corrected restriction to a line through `x`. -/
def cut (D : Matrix ι ι ℤ) (f : (ι → Z) → ℂ) (a : ι → ℤ) (x : ι → Z) (t : Z) :=
  f (x + tens a t) * phase (pair (D *ᵥ a) x) t

/-- Multivariate section by line tests. `D` is normally symmetric. -/
def Sec (T : Theta) (D : Matrix ι ι ℤ) (z : ι → Z) (f : (ι → Z) → ℂ) : Prop :=
  ∀ a x, T.Sec ((D *ᵥ a) ⬝ᵥ a) (pair a z + pair (D *ᵥ a) x) (cut D f a x)

variable {T : Theta} {D E : Matrix ι ι ℤ} {z w : ι → Z} {f g : (ι → Z) → ℂ}

theorem sec_const (c : ℂ) : Sec T (0 : Matrix ι ι ℤ) 0 (fun _ => c) := by
  intro a x
  simp
  convert T.sec_const c using 1
  funext; simp [cut]

theorem sec_zero : Sec T D z 0 :=
  fun _ _ => (T.sec_zero _ _).congr (fun _ => by simp [cut])

theorem Sec.add (hf : Sec T D z f) (hg : Sec T D z g) : Sec T D z (f+g) :=
  fun a x => ((hf a x).add (hg a x)).congr (fun _ => by simp [cut, add_mul])

theorem Sec.smul (hf : Sec T D z f) (c : ℂ) : Sec T D z (c • f) :=
  fun a x => ((hf a x).const_mul c).congr (fun _ => by simp [cut, mul_assoc])

theorem Sec.mul (hf : Sec T D z f) (hg : Sec T E w g) : Sec T (D+E) (z+w) (f*g) := by
  intro a x
  rw [add_mulVec, add_dotProduct, pair_add_right, pair_add_left, add_add_add_comm]
  refine ((hf a x).mul (hg a x)).congr fun t => ?_
  simp only [cut, Pi.mul_apply, add_mulVec, pair_add_left, phase.add_left]
  ring

theorem Sec.adjust (hf : Sec T D z f) (e : D = E) (h : z = w) : Sec T E w f :=
  e ▸ h ▸ hf

def space (T : Theta) (D : Matrix ι ι ℤ) (z : ι → Z) :
    Submodule ℂ ((ι → Z) → ℂ) where
  carrier := {f | Sec T D z f}
  add_mem' := Sec.add
  zero_mem' := sec_zero
  smul_mem' _ _ h := Sec.smul h _

theorem mem_space : f ∈ space T D z ↔ Sec T D z f := Iff.rfl

theorem space_mul : space T D z * space T E w ≤ space T (D+E) (z+w) :=
  Submodule.mul_le.mpr fun _ hf _ hg => Sec.mul hf hg

theorem Sec.prod {I : Type*} {s : Finset I} {D : I → Matrix ι ι ℤ} {z : I → ι → Z}
    {f : I → (ι → Z) → ℂ} (h : ∀ i ∈ s, Sec T (D i) (z i) (f i)) :
    Sec T (∑ i ∈ s, D i) (∑ i ∈ s, z i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, Finset.prod_empty]
    exact sec_const 1
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h i (by simp)).mul (ih (fun j hj => h j (by simp [hj])))

theorem sec_pull (v : ι → ℤ) {d : ℤ} {b : Z} {h : Z → ℂ} (hh : T.Sec d b h) :
    Sec T (d • vecMulVec v v) (tens v b) (fun x => h (pair v x)) := by
  intro a x
  rw [smul_mulVec, outer, smul_dotProduct, smul_dotProduct, pair_tens,
    pair_smul_left, pair_smul_left, dotProduct_comm a]
  refine (((hh.translate (pair v x)).pull (v ⬝ᵥ a)).adjust ?_ ?_).congr fun t => ?_
  · simp only [smul_eq_mul]; ring
  · rw [smul_add, smul_comm (v ⬝ᵥ a) d]
  · simp only [cut]
    rw [pair_add_right, pair_tens, smul_mulVec, outer, pair_smul_left,
      pair_smul_left, smul_comm d, phase.zsmul_right, ← phase.zsmul_left,
      add_comm]

end OAI.NumberTheory.RankCircuits.Spectral.Exterior
