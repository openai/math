module

public import OAI.NumberTheory.Transcendence.Schanuel.Window.DFT
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Register
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Flat window coordinates

`P` windows of `m` coordinates each. At window `p`, the tail has
`span p m` coordinates and is embedded from `p*m` onwards.

* `cut` tail → full (image conditions: the past vanishes)
* `see` tail → window
* `slide` forward one window, cutting off the end
* `spin` backward one window, cyclically

Uses complex matrices throughout.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Window

open Matrix Presentation
open scoped Kronecker

/-- Extract coordinates. Same entries as a PEquiv matrix in the injective case. -/
def rd {I J : Type} [DecidableEq I] (f : J → I) : Matrix J I ℂ :=
  (1 : Matrix I I ℂ).submatrix f id

section
variable {I J K : Type} [DecidableEq I] (f : J → I)

lemma rd_apply (j i) : rd f j i = (if f j = i then 1 else 0) := one_apply

lemma rd_adjoint_apply (i j) : (rd f)ᴴ i j = (if f j = i then 1 else 0) := by
  simp [rd_apply]

lemma rd_tensor [DecidableEq K] :
    rd f ⊗ₖ (1 : Matrix K K ℂ) = rd (Prod.map f id) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  simp [kroneckerMap_apply, rd_apply, one_apply, ite_and]
  split_ifs <;> rfl

lemma rd_mul [Fintype I] (M : Matrix I K ℂ) (j k) : (rd f * M) j k = M (f j) k := by
  simp [mul_apply, rd_apply]

lemma mul_rd_adj [Fintype I] (M : Matrix K I ℂ) (k j) : (M * (rd f)ᴴ) k j = M k (f j) := by
  simp [mul_apply, rd_apply]

lemma mul_rd [Fintype J] (M : Matrix K J ℂ) {i} (h : i ∉ Set.range f) (k) : (M * rd f) k i = 0 := by
  simp [mul_apply, rd_apply, show ∀ j, f j ≠ i from fun _ e => h ⟨_,e⟩]

lemma rd_epi [Fintype I] [DecidableEq J] (h : Function.Injective f) : rd f * (rd f)ᴴ = 1 := by
  ext i j
  simp only [mul_rd_adj, rd_apply, one_apply, h.eq_iff]

lemma rd_iso [Fintype J] (h : Function.Bijective f) : (rd f)ᴴ * rd f = 1 := by
  classical
  ext i j
  obtain ⟨i,rfl⟩ := h.surjective i
  obtain ⟨j,rfl⟩ := h.surjective j
  simp [mul_apply, rd_apply, h.injective.eq_iff, one_apply]
  simp only [eq_comm (a := j)]

lemma rd_diagonal [Fintype I] [Fintype J] [DecidableEq J] (d : I → ℂ) :
    rd f * diagonal d = diagonal (d ∘ f) * rd f := by
  ext i j
  by_cases h : f i = j <;> simp [rd_apply, h]

lemma diagonal_rd_adj [Fintype I] [Fintype J] [DecidableEq J] (d : I → ℂ) :
    diagonal d * (rd f)ᴴ = (rd f)ᴴ * diagonal (d ∘ f) := by
  ext i j
  by_cases h : f j = i <;> simp [rd_apply, h]

end

variable {P : ℕ} (p : Fin P) (m : ℕ)

def span : ℕ := P*m - p.val*m

lemma onward : p.val * m + m ≤ P * m := by
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ p.isLt

lemma le_span : m ≤ span p m := by unfold span; have := onward p m; omega

lemma span_le : span p m ≤ P*m := Nat.sub_le ..

instance [NeZero m] : NeZero (span p m) :=
  ⟨((NeZero.pos m).trans_le (le_span p m)).ne'⟩

def prior (i : Fin (p.val*m)) : Fin (P*m) :=
  i.castLE (Nat.mul_le_mul_right _ p.isLt.le)

def seat (i : Fin (span p m)) : Fin (P*m) :=
  ⟨p.val*m + i.val, by have := i.isLt; unfold span at *; omega⟩

def slot (i : Fin m) : Fin (span p m) :=
  i.castLE (le_span p m)

def port (i : Fin m) : Fin (P*m) :=
  seat p m (slot p m i)

def cut : Matrix (Fin (P*m)) (Fin (span p m)) ℂ := (rd (seat p m))ᴴ
def see : Matrix (Fin m) (Fin (span p m)) ℂ := rd (slot p m)

@[simp] lemma val_prior (i) : (prior p m i).val = i.val := rfl
@[simp] lemma val_seat (i) : (seat p m i).val = p.val*m + i.val := rfl
@[simp] lemma val_slot (i) : (slot p m i).val = i.val := rfl
@[simp] lemma val_port (i) : (port p m i).val = p.val*m + i.val := rfl

lemma prior_inj : Function.Injective (prior p m) := Fin.castLE_injective (Nat.mul_le_mul_right _ p.isLt.le)
lemma seat_inj : Function.Injective (seat p m) := by
  intro i j he
  simpa [Fin.ext_iff] using he
lemma slot_inj : Function.Injective (slot p m) := Fin.castLE_injective (le_span ..)
lemma port_inj : Function.Injective (port p m) := (seat_inj ..).comp (slot_inj ..)

lemma cut_iso : (cut p m)ᴴ * cut p m = 1 := by
  rw [cut, conjTranspose_conjTranspose, rd_epi _ (seat_inj ..)]

lemma see_epi : see p m * (see p m)ᴴ = 1 := rd_epi _ (slot_inj ..)

lemma first_iso (hp : p.val = 0) : cut p m * (cut p m)ᴴ = 1 := by
  rw [cut, conjTranspose_conjTranspose]
  exact rd_iso _ ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨seat_inj .., by simp [span,hp]⟩)

lemma last_iso (hp : p.val + 1 = P) : (see p m)ᴴ * see p m = 1 := by
  have : p.val*m + m = P*m := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, hp]
  exact rd_iso _ ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨slot_inj .., by simp [span, ← this]⟩)

lemma see_cut : see p m * (cut p m)ᴴ = rd (port p m) := by
  rw [see,cut,conjTranspose_conjTranspose]
  ext i j
  rw [rd_mul]
  rfl

lemma suffix_bijective : Function.Bijective (Sum.elim (prior p m) (seat p m)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro (i|i) (j|j) he <;> simp [Fin.ext_iff] at * <;> omega
  · rw [Fintype.card_sum]
    simp only [Fintype.card_fin]
    exact Nat.add_sub_of_le (Nat.mul_le_mul_right _ p.isLt.le)

lemma cut_mul_prior {I : Type} (M : Matrix (Fin (span p m)) I ℂ) (i j) :
    (cut p m * M) (prior p m i) j = 0 := by
  have ne (k) : seat p m k ≠ prior p m i := by simp [Fin.ext_iff]; omega
  simp [cut,mul_apply,rd_apply,ne]

lemma cut_mul_seat {I : Type} (M : Matrix (Fin (span p m)) I ℂ) (i j) :
    (cut p m * M) (seat p m i) j = M i j := by
  simp [cut,mul_apply,rd_apply,(seat_inj ..).eq_iff]

/-- Shift towards higher modes by one window, padding with zeros. -/
def slide (P m : ℕ) : Matrix (Fin (P*m)) (Fin (P*m)) ℂ :=
  Matrix.of fun i j => if i.val = j.val + m then 1 else 0

/-- Shift towards lower modes by one window, wrapping around cyclically. -/
def spin (P m : ℕ) [NeZero P] [NeZero m] : Matrix (Fin (P*m)) (Fin (P*m)) ℂ :=
  rd fun i => i + Fin.ofNat (P*m) m

lemma spin_dft (P m : ℕ) [NeZero P] [NeZero m] :
    spin P m * dft (P*m) =
      dft (P*m) * diagonal (fun j => ((sample j : ℂ)^m)⁻¹) := by
  ext i j
  rw [spin, rd_mul, mul_diagonal, dft_add, Fin.val_ofNat,
      ← pow_eq_pow_mod _ (coe_sample_pow j)]

section Neighbor

variable {p} {q : Fin P}

private lemma d_eq (h : q.val = p.val+1) :
    q.val*m = p.val*m + m := by rw [h,Nat.add_mul,one_mul]

lemma span_neighbor (h : q.val = p.val+1) :
    span p m = m + span q m := by
  have := onward q m
  have := d_eq m h
  unfold span
  omega

def nextSeat (h : q.val = p.val+1) (i : Fin (span q m)) : Fin (span p m) :=
  ⟨m + i.val, by rw [span_neighbor _ h]; omega⟩

@[simp] lemma val_nextSeat (h : q.val = p.val+1) (i) :
    (nextSeat m h i).val = m + i.val := rfl

lemma neighbor_bijective (h : q.val = p.val+1) :
    Function.Bijective (Sum.elim (slot p m) (nextSeat m h)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro (i|i) (j|j) e <;> simp [Fin.ext_iff] at e ⊢ <;> omega
  · simp only [Fintype.card_sum, Fintype.card_fin]
    exact (span_neighbor m h).symm

lemma neighbor_cut (h : q.val = p.val+1) :
    cut p m * (rd (nextSeat m h))ᴴ = cut q m := by
  ext i j
  rw [mul_rd_adj]
  simp only [cut, rd_adjoint_apply, Fin.ext_iff, val_seat, val_nextSeat, d_eq m h,
    Nat.add_assoc]

private def atopSlot (h : q.val = p.val+1) (i : Fin (span q m)) : Fin (span p m) :=
  ⟨i.val, by rw [span_neighbor _ h]; omega⟩

private lemma val_atopSlot (h : q.val = p.val+1) (i) :
    (atopSlot m h i).val = i.val := rfl

lemma slide_cut (h : q.val = p.val+1) :
    ∃ D : Matrix (Fin (span q m)) (Fin (span p m)) ℂ,
      slide P m * cut p m = cut q m * D ∧ see q m * D = see p m := by
  refine ⟨rd (atopSlot m h), ?_, ?_⟩
  · ext i j
    rw [cut,mul_rd_adj]
    obtain ⟨i|i,rfl⟩ := (suffix_bijective q m).surjective i
    · rw [Sum.elim_inl, cut_mul_prior, slide, of_apply, ite_eq_right]
      rw [val_prior,val_seat]
      have := d_eq m h
      omega
    · simp only [Sum.elim_inr, cut_mul_seat, slide, of_apply, val_seat, rd_apply,
        Fin.ext_iff, val_atopSlot]
      congr 1
      apply propext
      rw [d_eq m h]
      omega
  · ext i j
    rw [see,rd_mul]
    rfl

lemma spin_cut [NeZero P] [NeZero m] (h : q.val = p.val+1) :
    ∃ D : Matrix (Fin (span p m)) (Fin (span q m)) ℂ,
      spin P m * cut q m = cut p m * D ∧ see p m * D = see q m := by
  refine ⟨(rd (atopSlot m h))ᴴ, ?_, ?_⟩
  · ext i j
    rw [spin,cut, mul_rd_adj, rd_apply, mul_rd_adj, cut, rd_adjoint_apply]
    have e : seat q m j = seat p m (atopSlot m h j) + Fin.ofNat (P*m) m := by
      apply Fin.ext
      rw [Fin.val_add,Fin.val_ofNat,Nat.add_mod_mod,val_seat p,val_atopSlot]
      have : p.val*m + j.val + m = (seat q m j).val := by
        rw [val_seat,d_eq m h]
        omega
      rw [this, Nat.mod_eq_of_lt (seat q m j).isLt]
    simp [e, eq_comm (a := i)]
  · ext i j
    rw [see,rd_mul,rd_adjoint_apply,see,rd_apply]
    simp [Fin.ext_iff,val_atopSlot,eq_comm (a := j.val)]

end Neighbor

/-- If the rows of `F` in the past vanish, factor through the tail.
The window of the factored matrix is simply the window rows of `F`. -/
lemma factor {I X : Type} [Fintype X] [DecidableEq X]
    (F : Matrix (Fin (P*m) × X) I ℂ)
    (h : ∀ i x j, i.val < p.val*m → F (i,x) j = 0) :
    ∃ D : Matrix (Fin (span p m) × X) I ℂ,
      (cut p m ⊗ₖ 1) * D = F ∧
      (see p m ⊗ₖ 1) * D = F.submatrix (Prod.map (port p m) id) id := by
  refine ⟨F.submatrix (Prod.map (seat p m) id) id, ?_, ?_⟩
  · ext ⟨i,x⟩ j
    rw [mul_apply, Fintype.sum_prod_type]
    simp [kroneckerMap_apply,one_apply,cut,rd_apply]
    obtain ⟨i|i,rfl⟩ := (suffix_bijective p m).surjective i
    · have ne (k) : seat p m k ≠ prior p m i := by simp [Fin.ext_iff]; omega
      simp [ne,h (prior p m i) x j i.isLt]
    · simp [(seat_inj ..).eq_iff]
  · rw [see, rd_tensor]
    ext i j
    rw [rd_mul]
    rfl

variable {ι : Type}

/-- Register of indices `0` through `n-1`. -/
abbrev rack (n : ι → ℕ) [∀ i, NeZero (n i)] : Reg ι :=
  .mkOf fun i => Fin (n i)

/-- Register of indices over all windows, width `m`. -/
abbrev belt (P : ℕ) [NeZero P] (m : ι → ℕ) [∀ i, NeZero (m i)] : Reg ι :=
  rack fun i => P * m i

/-- Register for the tail. -/
abbrev aisle (p : Fin P) (m : ι → ℕ) [∀ i, NeZero (m i)] : Reg ι :=
  rack fun i => span p (m i)

lemma rack_dim (n : ι → ℕ) [∀ i, NeZero (n i)] (i) :
    (rack n).dim i = n i := by
  show (Fintype.card (Fin (n i)) : ℝ) = _
  rw [Fintype.card_fin]

end OAI.NumberTheory.Transcendence.Schanuel.Window
