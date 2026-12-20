module
public import OAI.NumberTheory.RankCircuits.Square.RowHt

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open Real NumberField

variable {K α ι κ ρ : Type*} [Field K]

/-- Certificate with fixed scalar denominator. -/
structure Clear (A : Matrix ι κ K) (b : K) (r : ℝ) : Prop where
  ne : b ≠ 0
  whole : IsIntegral ℤ b
  integral : Integral (b • A)
  house : Square.house b ≤ r
  row : rowHt (b • A) ≤ r

/-- Cost to clear a nonempty family with one scalar denominator. -/
def commonPrice (A : α → Matrix ι κ K) :=
  sInf {r | ∃ b, ∀ i, Clear (A i) b r}

def rowPrice (A : Matrix ι κ K) :=
  commonPrice (fun (_ : Unit) => A)

variable {A B : Matrix ι κ K} {a b : K} {r s : ℝ}

theorem Clear.nonneg (h : Clear A b r) : 0 ≤ r :=
  (house_nonneg _).trans h.house

theorem Clear.mono (h : Clear A b r) (hrs : r ≤ s) : Clear A b s :=
  {h with house := h.house.trans hrs, row := h.row.trans hrs}

theorem commonPrice_le [Nonempty α] {F : α → Matrix ι κ K} (h : ∀ i, Clear (F i) b r) :
    commonPrice F ≤ r :=
  csInf_le ⟨0,fun _ ⟨_,e⟩ => (e (Classical.arbitrary α)).nonneg⟩ ⟨b,h⟩

theorem Clear.rowPrice_le (h : Clear A b r) : rowPrice A ≤ r :=
  commonPrice_le fun _ => h

variable [NumberField K]

theorem Integral.clear (h : Integral A) : Clear A 1 (rowHt A) :=
  ⟨one_ne_zero,isIntegral_one,by simpa,by rw [house_one]; exact rowHt_nonneg _,by simp⟩

theorem Integral.rowPrice_le (h : Integral A) : rowPrice A ≤ rowHt A :=
  h.clear.rowPrice_le

variable [Finite ι]

theorem Clear.mul [Fintype κ] [Finite ρ] {B : Matrix κ ρ K}
    (h : Clear A a r) (h' : Clear B b s) : Clear (A * B) (a*b) (r+s) := by
  have e : (a*b) • (A * B) = (a • A) * (b • B) := by simp [mul_smul]; rw [smul_comm]
  exact ⟨mul_ne_zero h.ne h'.ne,h.whole.mul h'.whole,e.symm ▸ h.integral.mul h'.integral,
    (house_mul ..).trans (add_le_add h.house h'.house),
    e.symm ▸ (rowHt_mul ..).trans (add_le_add h.row h'.row)⟩

section
variable [Finite κ]

theorem Clear.neg (h : Clear A b r) : Clear (-A) b r :=
  ⟨h.ne,h.whole,by rw [smul_neg]; exact h.integral.neg,h.house,by rw [smul_neg,rowHt_neg]; exact h.row⟩

theorem Clear.add (h : Clear A a r) (h' : Clear B b s) :
    Clear (A+B) (a*b) (r+s+1) := by
  have e : (a*b) • (A+B) = b • (a • A) + a • (b • B) := by
    rw [mul_smul, smul_add, smul_add, smul_comm]
  refine ⟨mul_ne_zero h.ne h'.ne, h.whole.mul h'.whole,
    e.symm ▸ (h.integral.smul h'.whole).add (h'.integral.smul h.whole),
    (house_mul ..).trans ((add_le_add h.house h'.house).trans (le_add_of_nonneg_right zero_le_one)),?_⟩
  rw [e]
  apply (rowHt_add ..).trans
  gcongr
  exact max_le ((rowHt_smul ..).trans ((add_le_add h'.house h.row).trans (add_comm s r).le))
    ((rowHt_smul ..).trans (add_le_add h.house h'.row))

variable [Finite α]

private theorem commonClear_nonempty (F : α → Matrix ι κ K) :
    {r | ∃ b, ∀ i, Clear (F i) b r}.Nonempty := by
  obtain ⟨⟨b,hb⟩,h⟩ :=
    IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 K))
      (fun z : α × ι × κ => F z.1 z.2.1 z.2.2)
  have b_ne : (b : K) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero hb
  refine ⟨⨆ i, max (house (b:K)) (rowHt ((b:K) • F i)), (b:K), fun i => ?_⟩
  have le := le_ciSup (Set.finite_range (fun i => max (house (b:K)) (rowHt ((b:K) • F i)))).bddAbove i
  refine ⟨b_ne,b.property,fun j k => ?_,(max_le_iff.mp le).1,(max_le_iff.mp le).2⟩
  obtain ⟨a,ha⟩ := h (i,j,k)
  change (a:K) = ((b:K) • F i) j k at ha
  rw [← ha]
  exact a.property

theorem commonPrice_exists {F : α → Matrix ι κ K} (h : commonPrice F < r) :
    ∃ b, ∀ i, Clear (F i) b r := by
  obtain ⟨_,⟨b,e⟩,lt⟩ := exists_lt_of_csInf_lt (commonClear_nonempty _) h
  exact ⟨b,fun i => (e i).mono lt.le⟩

theorem rowPrice_exists (h : rowPrice A < r) : ∃ b, Clear A b r := by
  obtain ⟨b,hb⟩ := commonPrice_exists h
  exact ⟨b,hb ()⟩

variable [Nonempty α] (F G : α → Matrix ι κ K)

theorem commonPrice_nonneg : 0 ≤ commonPrice F :=
  le_csInf (commonClear_nonempty _) (fun _ ⟨_,e⟩ => (e (Classical.arbitrary α)).nonneg)

theorem rowPrice_nonneg (A : Matrix ι κ K) : 0 ≤ rowPrice A :=
  commonPrice_nonneg _

theorem commonPrice_add :
    commonPrice (fun i => F i + G i) ≤ commonPrice F + commonPrice G + 1 := by
  refine le_of_forall_pos_le_add fun ε h => ?_
  obtain ⟨_,f⟩ := commonPrice_exists (lt_add_of_pos_right (commonPrice F) (half_pos h))
  obtain ⟨_,g⟩ := commonPrice_exists (lt_add_of_pos_right (commonPrice G) (half_pos h))
  exact (commonPrice_le (fun i => (f i).add (g i))).trans_eq (by ring)

theorem rowPrice_add (A B : Matrix ι κ K) :
    rowPrice (A+B) ≤ rowPrice A + rowPrice B + 1 :=
  commonPrice_add (fun (_:Unit) => A) (fun _ => B)

theorem commonPrice_neg : commonPrice (fun i => -F i) = commonPrice F := by
  have le (F : α → Matrix ι κ K) : commonPrice (fun i => -F i) ≤ commonPrice F :=
    le_csInf (commonClear_nonempty _) (fun _ ⟨_,e⟩ => commonPrice_le (fun i => (e i).neg))
  apply le_antisymm (le F)
  simpa using le (fun i => -F i)

theorem rowPrice_neg (A : Matrix ι κ K) : rowPrice (-A) = rowPrice A :=
  commonPrice_neg (fun (_:Unit) => A)

omit [NumberField K] [Finite ι] [Finite κ] in
theorem commonPrice_const (α : Type*) [Nonempty α] (A : Matrix ι κ K) :
    commonPrice (fun (_:α) => A) = rowPrice A := by
  simp [rowPrice,commonPrice]

theorem rowPrice_zero : rowPrice (0 : Matrix ι κ K) = 0 :=
  le_antisymm (integral_zero.rowPrice_le.trans_eq rowHt_zero) (rowPrice_nonneg _)

end

theorem rowPrice_one [DecidableEq ι] : rowPrice (1 : Matrix ι ι K) = 0 :=
  le_antisymm (integral_one.rowPrice_le.trans_eq rowHt_one) (rowPrice_nonneg _)

variable [Fintype κ] [Finite ρ]

theorem commonPrice_mul [Finite α] [Nonempty α] (F : α → Matrix ι κ K) (G : α → Matrix κ ρ K) :
    commonPrice (fun i => F i * G i) ≤ commonPrice F + commonPrice G := by
  refine le_of_forall_pos_le_add fun ε h => ?_
  obtain ⟨_,f⟩ := commonPrice_exists (lt_add_of_pos_right (commonPrice F) (half_pos h))
  obtain ⟨_,g⟩ := commonPrice_exists (lt_add_of_pos_right (commonPrice G) (half_pos h))
  exact (commonPrice_le (fun i => (f i).mul (g i))).trans_eq (by ring)

theorem rowPrice_mul (A : Matrix ι κ K) (B : Matrix κ ρ K) :
    rowPrice (A * B) ≤ rowPrice A + rowPrice B :=
  commonPrice_mul (fun (_:Unit) => A) (fun _ => B)

end OAI.NumberTheory.RankCircuits.Square
