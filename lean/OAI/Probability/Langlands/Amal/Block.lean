module

public import OAI.Probability.Langlands.Amal.Degree

/-!
# Blocks of slots

Side-by-side placements (for the word precategory).
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands.Amal

variable {Λ : Type}

namespace Rotor

def skip (m : ℕ) : ℕ ↪ ℕ := ⟨(m + ·), fun _ _ => Nat.add_left_cancel⟩

@[simp] theorem skip_apply (m k) : skip m k = m + k := rfl

def flip (m n : ℕ) : Rotor Λ where
  dst k := if k < m then n+k else if k < m+n then k-m else k
  lab _ := []
  inj := by
    intro i j h
    dsimp at h
    split_ifs at h <;> omega
  finite := by
    have h : (Set.Iio (m+n)).Finite := by simpa using (Finset.range (m+n)).finite_toSet
    apply h.subset
    intro i hi
    by_contra hn
    rw [Set.mem_Iio] at hn
    exact hi ⟨by rw [ite_eq_right (by omega), ite_eq_right hn], rfl⟩

theorem flip_dst (m n k) :
    (flip (Λ := Λ) m n).dst k = if k < m then n+k else if k < m+n then k-m else k :=
  rfl

@[simp] theorem flip_lab (m n k) : (flip (Λ := Λ) m n).lab k = [] := rfl

theorem flip_on (m n) : (flip (Λ := Λ) m n).On (Set.Iio (m+n)) := by
  intro k hk
  rw [Set.mem_Iio] at hk
  exact ⟨by rw [flip_dst, ite_eq_right (by omega), ite_eq_right hk], rfl⟩

@[simp] theorem flip_zero (m) : flip (Λ := Λ) m 0 = 1 := by
  ext i
  · rw [flip_dst, one_dst]
    split_ifs <;> omega
  · rfl

theorem flip_flip (m n) : flip (Λ := Λ) m n * flip n m = 1 := by
  ext i
  · rw [mul_dst, flip_dst, flip_dst, one_dst]
    split_ifs <;> omega
  · simp

theorem flip_add (m n l) :
    flip (Λ := Λ) m (n+l) = flip m n * place (skip n) (flip m l) := by
  have key (i) :
      (flip (Λ := Λ) m (n+l)).dst i = (flip m n * place (skip n) (flip (Λ := Λ) m l)).dst i ∧
      (flip (Λ := Λ) m n * place (skip n) (flip m l)).lab i = [] := by
    simp only [mul_dst, mul_lab, flip_lab, List.nil_append]
    set j := (flip (Λ := Λ) m n).dst i with hj
    have hj' := hj.trans (flip_dst _ _ _)
    by_cases h : n ≤ j
    · let k := j-n
      have hk : j = skip n k := (Nat.add_sub_of_le h).symm
      rw [hk, place_dst, place_lab]
      refine ⟨?_, rfl⟩
      rw [skip_apply, flip_dst, flip_dst]
      rw [skip_apply] at hk
      split_ifs at hj' ⊢ <;> omega
    have hjr : j ∉ Set.range (skip n) := by rintro ⟨_,he⟩; rw [skip_apply] at he; omega
    obtain ⟨d,l⟩ := place_on (skip n) (flip (Λ := Λ) m l) hjr
    rw [d, flip_dst]
    refine ⟨?_, l⟩
    split_ifs at hj' ⊢ <;> omega

  exact ext (fun i => (key i).1) (fun i => (key i).2.symm)

end Rotor

namespace Slots

variable {κ : Type}

def shift (d : Degree κ) : Slots Λ κ →* Slots Λ κ :=
  place (fun i => Rotor.skip (d i))

@[simp] theorem row_shift (d : Degree κ) (x : Slots Λ κ) (i) :
    (shift d x).row i = Rotor.place (Rotor.skip (d i)) (x.row i) := rfl

@[simp] theorem shift_zero (x : Slots Λ κ) : shift 0 x = x := by
  have h : Rotor.skip 0 = .refl _ := by ext; simp
  simp [shift, h]

theorem shift_add (d e : Degree κ) (x : Slots Λ κ) :
    shift (d+e) x = shift d (shift e x) := by
  unfold shift
  rw [← place_trans]
  congr 2
  ext
  simp [Nat.add_assoc]

variable {d e : Degree κ} {x y : Slots Λ κ}

theorem Fits.pair (hx : x.Fits d) (hy : y.Fits e) :
    (x * shift d y).Fits (d+e) := by
  intro i
  rw [row_mul, row_shift, Degree.add_apply]
  refine ((hx i).mono ?_).mul (((hy i).place _).mono ?_)
  · exact fun _ hk => Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _)
  · rintro _ ⟨k,hk,rfl⟩
    exact Nat.add_lt_add_left hk _

theorem Fits.comm (hx : x.Fits d) (y : Slots Λ κ) :
    x * shift d y = shift d y * x :=
  ext fun i => (hx i).comm (Rotor.place_on _ _) (Set.disjoint_right.mpr (by
    rintro _ ⟨k,rfl⟩
    exact Nat.not_lt.mpr (Nat.le_add_right _ _)))

def braid (d e : Degree κ) : Slots Λ κ where
  row i := Rotor.flip (d i) (e i)
  finite := mk_fin e.finite (by
    intro i hi
    rw [show e i = 0 from not_not.mp hi, Rotor.flip_zero])

@[simp] theorem row_braid (d e : Degree κ) (i) :
    (braid (Λ := Λ) d e).row i = Rotor.flip (d i) (e i) := rfl

theorem braid_fits (d e : Degree κ) : (braid (Λ := Λ) d e).Fits (d+e) :=
  fun _ => Rotor.flip_on _ _

@[simp] theorem braid_braid (d e : Degree κ) :
    braid (Λ := Λ) d e * braid e d = 1 :=
  ext fun _ => Rotor.flip_flip _ _

@[simp] theorem braid_zero (d : Degree κ) : braid (Λ := Λ) d 0 = 1 :=
  ext fun _ => Rotor.flip_zero _

theorem braid_add (d e f : Degree κ) :
    braid (Λ := Λ) d (e+f) = braid d e * shift e (braid d f) :=
  ext fun _ => Rotor.flip_add _ _ _

theorem Fits.braid_nat (hx : x.Fits d) (hy : y.Fits e) :
    x * shift d y * braid d e = braid d e * (y * shift e x) := by
  let p : (Slots Λ κ)ˣ := ⟨braid d e, braid e d, braid_braid d e, braid_braid e d⟩

  have ha : x * braid d e = braid d e * shift e x := by
    simpa [p, shift] using hx.place_conj (a := fun _ => .refl _)
      (b := fun i => Rotor.skip (e i)) p (by
        intro i k hk; simp [p, Rotor.flip_dst, hk])
  have hb : shift d y * braid d e = braid d e * y := by
    simpa [p, shift] using hy.place_conj (a := fun i => Rotor.skip (d i))
      (b := fun _ => .refl _) p (by
        intro i k hk; simp [p, Rotor.flip_dst, hk])
  rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc, hy.comm]

private def unzip (m : ℕ) : ℕ ↪ ℕ where
  toFun k := if k < m then evens k else odds (k-m)
  inj' := by
    intro i j h
    simp only [evens_apply, odds_apply] at h
    split_ifs at h <;> omega

private theorem exists_pack (d e : Degree κ) :
    ∃ p : (Slots Λ κ)ˣ, ∀ x y : Slots Λ κ, x.Fits d → y.Fits e →
      ev x * od y * p.val = p.val * (x * shift d y) := by
  obtain ⟨p,hp⟩ := extend (Λ := Λ) (d+e) (fun i => (unzip (d i)).injective.injOn)
    (fun _ => Function.injective_id.injOn)
  refine ⟨p, ?_⟩
  intro x y hx hy
  have ha := hx.place_conj (a := fun _ => evens) (b := fun _ => .refl _) p (by
    intro i k hk
    simpa [unzip, hk] using hp i k (by simp only [Degree.add_apply]; omega))

  have hb := hy.place_conj (a := fun _ => odds) (b := fun i => Rotor.skip (d i)) p (by
    intro i k hk
    simpa [unzip, show ¬d i + k < d i by omega] using hp i (d i + k) (by simp [hk]))
  unfold ev od shift
  rw [mul_assoc, hb, ← mul_assoc, ha, place_refl, mul_assoc]

/-- Permutation packing interleaved slots into blocks. -/
@[no_expose] def pack (d e : Degree κ) : (Slots Λ κ)ˣ :=
  (exists_pack d e).choose

theorem pack_spec (hx : x.Fits d) (hy : y.Fits e) :
    ev x * od y * (pack d e).val = (pack d e).val * (x * shift d y) :=
  (exists_pack d e).choose_spec x y hx hy

end Slots

end OAI.Probability.Langlands.Amal
