module

public import OAI.RepresentationTheory.Langlands.SCusp.ResidueMatrix.PrimaryMatrix
public import OAI.RepresentationTheory.Langlands.SCusp.ResidueMatrix.Adapt

/-!
# Coprime splitting obstruction, residue algebra

For a matrix admitting a nontrivial central idempotent in homogeneous
degree zero, choose graded coordinates so this is a block projector.
The two blocks are orthogonal for intertwining. We prove the resulting
transitivity by lower unipotents on lifts through lower rectangles,
for use in sliding weights.
-/

@[expose] public section

noncomputable section

namespace OAI.RepresentationTheory.Langlands.SCusp

namespace ResidueMatrix

open Matrix Polynomial

variable {Γ k n : Type} [AddCommGroup Γ] [Field k]

/-- Support in lower off-diagonal block. -/
def Lower (b : n → Bool) (X : Matrix n n k) : Prop :=
  ∀ i j, X i j ≠ 0 → b j < b i

lemma Lower.zero_of {b} {X : Matrix n n k} (h : Lower b X)
    {i j} (hij : b i ≤ b j) : X i j = 0 :=
  not_ne_iff.mp fun hn => (h i j hn).not_ge hij

lemma Lower.piece' {b} {X : Matrix n n k} (h : Lower b X)
    (w : n → Γ) (a : Γ) : Lower b (piece w a X) := by
  intro i j hn
  apply h
  contrapose! hn
  simp [piece_apply,hn]

variable [Fintype n] [DecidableEq n] {b : n → Bool} {X Y Z : Matrix n n k}

lemma commute_proj :
    Commute Y (proj k b) ↔ ∀ i j, Y i j ≠ 0 → b i = b j := by
  change Y * _ = _ ↔ _
  rw [← Matrix.ext_iff]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [proj, mul_diagonal, diagonal_mul]
  cases b i <;> cases b j <;> simp [eq_comm]

lemma lower_iff :
    Lower b X ↔ X * proj k b = X ∧ proj k b * X = 0 := by
  constructor
  · intro h; constructor
    · ext i j
      rw [proj,mul_diagonal]
      cases hj : b j
      · simp
      · rw [h.zero_of (by simp [hj]), zero_mul]
    · ext i j
      rw [proj,diagonal_mul]
      cases hi : b i
      · rw [h.zero_of (by simp [hi]),mul_zero]; rfl
      · simp
  · rintro ⟨h,h'⟩ i j hn
    have hx := congrArg (fun M => M i j) h.symm
    have hx' := congrArg (fun M => M i j) h'
    simp only [proj,mul_diagonal,diagonal_mul,Matrix.zero_apply] at hx hx'
    have hj : b j = false := by
      by_contra! hj
      simp [hj,hn] at hx
    have hi : b i = true := by
      by_contra! hi
      simp [hi,hn] at hx'
    simp [hi,hj]

lemma Lower.sub (h : Lower b X) (h' : Lower b Z) : Lower b (X-Z) := by
  rw [lower_iff] at *
  constructor
  · rw [sub_mul,h.1,h'.1]
  · rw [mul_sub,h.2,h'.2,sub_self]

lemma Lower.mul (h : Lower b X) (hc : Commute Y (proj k b)) : Lower b (X*Y) := by
  rw [lower_iff] at *
  exact ⟨by rw [mul_assoc,hc.eq,← mul_assoc,h.1],
    by rw [← mul_assoc,h.2,zero_mul]⟩

lemma Lower.mul_left (h : Lower b X) (hc : Commute Y (proj k b)) : Lower b (Y*X) := by
  rw [lower_iff] at *
  exact ⟨by rw [mul_assoc,h.1], by rw [← mul_assoc,← hc.eq,mul_assoc,h.2,mul_zero]⟩

lemma Lower.zero_mul (h : Lower b X) (h' : Lower b Z) : X*Z=0 := by
  rw [lower_iff] at *
  rw [← h.1,mul_assoc,h'.2,mul_zero]

/-- A nontrivial central cut. -/
structure Fork (b : n → Bool) (Y : Matrix n n k) : Prop where
  falseSide : ∃ i, b i = false
  trueSide : ∃ i, b i = true
  central : Central Y (proj k b)

lemma Fork.comm (h : Fork b Y) : Commute Y (proj k b) :=
  h.central Y (Commute.refl _)

lemma Fork.diagonal (h : Fork b Y) : ∀ i j, Y i j ≠ 0 → b i = b j :=
  commute_proj.mp h.comm

lemma Fork.solve [Finite k] (h : Fork b Y) (hz : Lower b Z) :
    ∃ X, Lower b X ∧ X*Y - Y*X = Z := by
  let L := {X : Matrix n n k // Lower b X}
  let T (X : L) : L :=
    ⟨_, (X.property.mul h.comm).sub (X.property.mul_left h.comm)⟩
  have hi : Function.Injective T := by
    intro X X' he
    have hv : X.val*Y - Y*X.val = X'.val*Y - Y*X'.val := congrArg Subtype.val he
    have hc : Commute (X.val-X'.val) Y := by
      unfold Commute SemiconjBy
      rw [sub_mul,mul_sub]
      rw [sub_eq_iff_eq_add.mp hv]
      abel
    have hm := lower_iff.mp (X.property.sub X'.property)
    exact Subtype.ext (sub_eq_zero.mp (by rw [← hm.1,(h.central _ hc).eq,hm.2]))
  obtain ⟨X,hX⟩ := (Finite.surjective_of_injective hi) (⟨Z,hz⟩ : L)
  exact ⟨_,X.property,congrArg Subtype.val hX⟩

variable {w : n → Γ} {a : Γ}

lemma Fork.lift [Finite k] (h : Fork b Y) (hy : Graded w a Y)
    (hd : Graded w a Z) (hl : Lower b (Z-Y)) :
    ∃ X, Lower b X ∧ Graded w 0 X ∧ (1+X)*Y=Z*(1+X) := by
  obtain ⟨X,hx,he⟩ := h.solve hl
  refine ⟨_, hx.piece' w 0, graded_piece _ _ _, ?_⟩
  have he' : piece w 0 X * Y - Y * piece w 0 X = Z-Y := by
    rw [hy.piece_mul, hy.mul_piece, add_zero, zero_add, ← piece_sub, he, (hd.sub hy).piece_eq]
  have hz := hl.zero_mul (hx.piece' w 0)
  rw [sub_mul, sub_eq_zero] at hz
  rw [add_mul,one_mul,mul_add,mul_one,hz,sub_eq_iff_eq_add.mp he']
  abel

lemma commute_frame (g : (Matrix n n k)ˣ) (hc : Commute X Y) :
    Commute (inFrame g X) (inFrame g Y) := by
  unfold Commute SemiconjBy
  rw [← inFrame_mul,← inFrame_mul,hc.eq]

lemma Central.frame (h : Central Y Z) (g) :
    Central (inFrame g Y) (inFrame g Z) := by
  intro U hU
  have h' := commute_frame (g⁻¹) hU
  rw [inFrame_inv] at h'
  have h'' := commute_frame ((g⁻¹)⁻¹) (h _ h')
  rwa [inFrame_inv, inv_inv] at h''

/-- No graded conjugate admits a fork. -/
def Joint (w : n → Γ) (Y : Matrix n n k) : Prop :=
  ∀ (g : (Matrix n n k)ˣ), Graded w 0 g.val → ∀ b, ¬ Fork b (inFrame g Y)

lemma Joint.central (h : Joint w Y) {E : Matrix n n k}
    (hc : Central Y E) (hd : Graded w 0 E) (hi : E*E=E) : E=0 ∨ E=1 := by
  obtain ⟨g,b,hg,he⟩ := diagonal_idem hd hi
  by_cases hf : ∃ i, b i = false
  · by_cases ht : ∃ i, b i = true
    · exact (h g hg b ⟨hf,ht,he ▸ hc.frame g⟩).elim
    right
    push Not at ht
    rw [← inFrame_inv g E, he]
    simp [proj,ht,inFrame_one]
  · left
    push Not at hf
    rw [← inFrame_inv g E, he]
    simp [proj,hf,inFrame_zero]

lemma Joint.det_ne [Finite k] (h : Joint w Y) (hy : Graded w a Y)
    (hn : ¬∃ m : ℕ, Y^m=0) : Y.det ≠ 0 := by
  obtain ⟨m,hm,he⟩ := idem_power Y
  have hv : Y^m ≠ 0 := fun hz => hn ⟨_,hz⟩
  have hd := hy.pow m
  have hd' := hd.mul hd
  rw [he] at hd'
  have ha : m • a = 0 := by
    apply add_left_cancel (a := m • a)
    rw [add_zero]
    exact hd'.eq_degree hd hv
  rw [ha] at hd
  have hu := (h.central (central_pow _ _) hd he).resolve_left hv
  apply_fun det at hu
  intro hz
  simp [det_pow,hz,hm] at hu

lemma Joint.unshifted (h : Joint (0 : n → Γ) Y) (E) (hc : Central Y E) (hi : E*E=E) :
    E=0 ∨ E=1 :=
  h.central hc (fun _ _ _ => sub_self 0) hi
end ResidueMatrix
end OAI.RepresentationTheory.Langlands.SCusp
