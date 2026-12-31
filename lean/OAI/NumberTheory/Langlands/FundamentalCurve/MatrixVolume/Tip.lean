module

public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.CriticalAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Tick

/-! Layout expression for the shortened system. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume

open Matrix Set Filter Topology
open scoped Analysis.Langlands.Frobenius BlockNorm ComplexOrder

variable {n : ℕ} {ι κ τ : Type} {A : StarSubalgebra ℝ (Mat n)}

variable {a : ℝ} {V : Volume n} {D E : Sq n ι} {x y : ι → Mat n}


namespace Tip

open Rows

variable (L : Laws A a V)


open Classical in
def cutCount (N : ι → ℕ) (i : ι) (j : ℕ) : ι → ℕ := fun k => if k = i then j else N k

lemma cutCount_apply [DecidableEq ι] (N : ι → ℕ) (i : ι) (j : ℕ) (k : ι) :
    cutCount N i j k = if k = i then j else N k := by
  by_cases h : k = i <;> simp [cutCount,h]

lemma cutCount_le {N : ι → ℕ} {i : ι} {j} (h : j ≤ N i) : cutCount N i j ≤ N := by
  classical
  intro k
  rw [cutCount_apply]; split
  · subst k; exact h
  · exact le_rfl

def w (a : ℝ) (q : Sq n Unit) (N j : ℕ) :=
  N * (1 - exitLength a q N j)

def ticket (L : Laws A a V) (q : Sq n Unit) (N : ι → ℕ) (i : ι) (j : ℕ) :=
  L.special i (N i) (w a q (N i) j)

def plan (L : Laws A a V) (q : Sq n Unit) (N : ι → ℕ) (i : ι) (j : ℕ) :=
  (many N (cutCount N i j)).more (ticket L q N i j)

variable [DecidableEq ι]

def allVol (V : Volume n) (a : ℝ) (D : Sq n ι) (N : ι → ℕ) :=
  V.v ((many N N).mat a (D-1))

def shortVol [Fintype ι] (L : Laws A a V) (D : Sq n ι) (N : ι → ℕ) (i : ι) (j : ℕ) :=
  V.v ((plan L (pivot D i) N i j).mat a (D-1))

lemma leaves_eq (D : Sq n ι) (N : ι → ℕ) :
    leaves a N D = (many N N).mat a (D-1) := by
  unfold leaves
  ext i j : 1
  simp [Rows.mat,many,Ticket.basic,smul_smul,base]
  rw [add_comm]; by_cases he : i=j <;> simp [he] <;> congr!

private lemma kept_equiv (N : ι → ℕ) (i : ι) (j : Fin (N i)) :
    ∃ e : (Copies (cutCount N i j) ⊕ Unit) ≃ Kept N i j,
      (∀ k, (e (.inl k)).val.1 = k.1) ∧ (e (.inr ())).val = ⟨i,j⟩ := by
  let f : Copies (cutCount N i j) → Kept N i j := fun k =>
    ⟨⟨k.1, ⟨k.2.val,k.2.isLt.trans_le (cutCount_le j.isLt.le _)⟩⟩, fun he => by
      have h := k.2.isLt.le
      exact h.trans (by rw [he,cutCount_apply,ite_eq_left rfl])⟩
  let g : Kept N i j := ⟨⟨i,j⟩,fun _ => le_rfl⟩
  have h (k) : f k ≠ g := by
    intro e
    have he : k.1 = i := congrArg (fun x => x.val.1) e
    have he' : k.2.val = j.val := congrArg (fun x => x.val.2.val) e
    exact k.2.isLt.ne (by rw [he',he,cutCount_apply,ite_eq_left rfl])
  refine ⟨Equiv.ofBijective (Sum.elim f (fun _ => g)) ⟨?_,?_⟩, fun _ => rfl, rfl⟩
  · rintro (⟨k,l⟩|_) (⟨k',l'⟩|_) e
    · have he : k=k' := congrArg (fun x => x.val.1) e
      subst k'
      rw [show l=l' from Fin.ext (congrArg (fun x => x.val.2.val) e)]
    · exact (h _ e).elim
    · exact (h _ e.symm).elim
    · rfl
  · rintro ⟨⟨k,l⟩,hk⟩
    by_cases hlt : l.val < cutCount N i j k
    · exact ⟨.inl ⟨k,⟨l.val,hlt⟩⟩,rfl⟩
    rw [cutCount_apply] at hlt
    split at hlt
    · subst k
      have : l=j := Fin.ext ((hk rfl).antisymm (not_lt.mp hlt))
      subst l
      exact ⟨.inr (),rfl⟩
    · exact (hlt l.isLt).elim

private lemma kept_mat (N : ι → ℕ) (i : ι) (j : Fin (N i)) (q : Sq n Unit) :
    ∃ e : (Copies (cutCount N i j) ⊕ Unit) ≃ Kept N i j,
      (shortened a N D q i j).submatrix e e =
        ((many N (cutCount N i j)).more (.basic i (Real.sqrt (N i))⁻¹
          (1-exitLength a q (N i) j))).mat a (D-1) := by
  obtain ⟨e,he,hj⟩ := kept_equiv N i j
  refine ⟨e,?_⟩
  unfold shortened bump
  rw [leaves_eq,
    show (⟨⟨i,j⟩,fun _ => le_rfl⟩ : Kept N i j) = e (.inr ()) from Subtype.ext hj.symm]
  ext k l : 1
  simp only [submatrix_apply,Matrix.add_apply,Rows.mat,of_apply,single,Subtype.val_inj,e.injective.eq_iff]
  rcases k with (k|⟨⟩) <;> rcases l with (l|⟨⟩) <;>
    simp [more,many,Ticket.basic,he,hj]
  rw [add_assoc]
  simp [diagVal,sub_eq_add_neg,add_div,add_smul]

lemma short_eq [Fintype ι] (h : Herm A D) (N : ι → ℕ) (i : ι) (j : Fin (N i)) :
    N i * V.v (shortened a N D (pivot D i) i j) = shortVol L D N i j := by
  obtain ⟨e,he⟩ := kept_mat (a := a) (D := D) N i j (pivot D i)
  have hd := h.sub Herm.one
  have hs : Herm A (shortened a N D (pivot D i) i j) := by
    rw [shortened,leaves_eq]
    exact (((bound_many A le_rfl).ok.herm hd _).submatrix _).bump ..
  have hn : (0:ℝ) < N i := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  rw [← L.perm e hs,he,L.more_scale (bound_many A (cutCount_le j.isLt.le)).ok hd i hn]
  rfl

omit [DecidableEq ι] in
lemma bound_plan [Fintype ι] (N : ι → ℕ) (i : ι) {j : ℕ} (hj : j < N i)
    {q : Sq n Unit} {R} (hR : 0 ≤ R) (hw : w a q (N i) j ≤ R) :
    Bound A (plan L q N i j) (Fintype.card ι + (R+1)) := by
  have h := bound_many A (cutCount_le hj.le)
  refine ⟨h.ok.more (L.ok_special ..),?_,?_⟩
  · rw [Fintype.sum_sum_type]
    simp only [Fintype.sum_unique]
    exact add_le_add h.mass (show (1:ℝ) ≤ R+1 by linarith)
  · rw [Fintype.sum_sum_type]
    simp only [Fintype.sum_unique]
    exact add_le_add h.fee (show w a q (N i) j - 1 ≤ R+1 by linarith)

end Tip
end OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume
