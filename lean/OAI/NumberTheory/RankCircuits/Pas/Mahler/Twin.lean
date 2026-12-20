module
public import OAI.NumberTheory.RankCircuits.Pas.Mahler.Matrix

/-! Twin row indexing and interpolation graphs. -/

@[expose] public section
namespace OAI.NumberTheory.RankCircuits.Pas
open Matrix

abbrev Twin (m : ℕ) := Bool × Fin m

variable {m : ℕ}

def twinEquiv (m : ℕ) : Twin m ≃ Fin (2*m) :=
  (finTwoEquiv.symm.prodCongr (Equiv.refl _)).trans finProdFinEquiv

def fstRow (i : Fin m) := twinEquiv m (false, i)

def sndRow (i : Fin m) := twinEquiv m (true, i)

lemma val_fstRow (i : Fin m) : (fstRow i).val = i.val := by
  show i.val + m*0 = _
  simp

lemma val_sndRow (i : Fin m) : (sndRow i).val = m + i.val := by
  show i.val + m*1 = _
  simp [add_comm]

lemma twinCases {P : Fin (2*m) → Prop} (h₁ : ∀ i, P (fstRow i))
    (h₂ : ∀ i, P (sndRow i)) (j : Fin (2*m)) : P j := by
  obtain ⟨⟨b, i⟩, rfl⟩ := (twinEquiv m).surjective j
  cases b
  · exact h₁ i
  · exact h₂ i

lemma sum_twin {A : Type*} [AddCommMonoid A] (f : Fin (2*m) → A) :
    ∑ i, f i = ∑ i, f (fstRow i) + ∑ i, f (sndRow i) := by
  rw [← (twinEquiv m).sum_comp f, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  rfl

def orient (r : Bool) : Equiv.Perm (Fin m) :=
  if r then Fin.revPerm else Equiv.refl _

def xorFlip (b : Bool) : Equiv.Perm Bool :=
  ⟨Bool.xor b, Bool.xor b, by decide +revert, by decide +revert⟩

def twinOrder (b : Bool) (rev : Bool → Bool) : Fin (2*m) ≃ Twin m :=
  (twinEquiv m).symm.trans ((xorFlip b).prodShear
    (fun a => orient (rev (xorFlip b a))))

lemma twinOrder_first (b : Bool) (rev : Bool → Bool) (i : Fin m) :
    twinOrder b rev (fstRow i) = (b, orient (rev b) i) := by
  rw [fstRow, twinOrder, Equiv.trans_apply, Equiv.symm_apply_apply]
  cases b <;> rfl

lemma twinOrder_second (b : Bool) (rev : Bool → Bool) (i : Fin m) :
    twinOrder b rev (sndRow i) = ((!b), orient (rev (!b)) i) := by
  rw [sndRow, twinOrder, Equiv.trans_apply, Equiv.symm_apply_apply]
  cases b <;> rfl

def twinNode (t : Bool → ℤ) (a : Twin m) : ℤ := a.2 + t a.1

def graphM (m : ℕ) (x : ℤ) : Matrix (Twin m) (Fin m) ℤ :=
  interpM m (twinNode (fun b => if b then x else 0))

lemma graphM_false (x : ℤ) (i j : Fin m) :
    graphM m x (false, i) j = if i = j then 1 else 0 := by
  simp [graphM, interpM_apply, twinNode, cardPoly_nat]

lemma graphM_true (x : ℤ) (i j : Fin m) :
    graphM m x (true, i) j = shiftM m x i j := rfl

theorem graphM_factor (m : ℕ) (t : Bool → ℤ) :
    ∃ Q : Matrix (Fin (2*m)) (Fin m) ℤ,
      binM (2*m) (twinNode t) * Q = graphM m (t true - t false) ∧
      (∀ i j, m ≤ i.val → Q i j = 0) := by
  let f (j : Fin m) (x : ℤ) := cardPoly j (x + -t false)
  have hf (j) : IsMahler m (f j) := (isMahler_cardPoly j).shift _
  refine ⟨of (fun i j => mcoeff (f j) i), ?_, fun i j h => (hf j).coeff_eq_zero h⟩
  ext ⟨b, i⟩ j
  have he : graphM m (t true - t false) (b,i) j = f j (twinNode t (b,i)) := by
    cases b <;> simp [graphM, interpM_apply, f, twinNode, sub_eq_add_neg, add_assoc]
  rw [he]
  simpa only [zsmul_eq_mul, Int.cast_id, Matrix.mul_apply, binM_apply, of_apply] using
    (((hf j).mono (Nat.le_mul_of_pos_left _ Nat.zero_lt_two)).newton (twinNode t (b,i))).symm

end OAI.NumberTheory.RankCircuits.Pas
