module

public import OAI.Combinatorics.Langlands.Pi
public import OAI.NumberTheory.Langlands.Score.Score

/-!
# Scores on a product

`Score.pi` packs a tuple of scores as a single score in the product lattice.
`Score.coord` extracts one coordinate.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Score

variable {ι : Type*} {L : ι → Type*} [∀ i, CompleteLattice (L i)]

/-- One score in each coordinate. -/
def pi (f : ∀ i, Score (L i)) : Score (∀ i, L i) where
  ge t i := (f i).ge t
  ge_eq _ := funext fun i => by rw [iInf_apply]; simp only [iInf_apply]; exact (f i).ge_eq _
  iSup_ge_eq_top := funext fun i => by simp
  iInf_ge_eq_bot := funext fun i => by simp

/-- Extract a component. -/
def coord (i : ι) (F : Score (∀ i, L i)) : Score (L i) where
  ge t := F.ge t i
  ge_eq t := by rw [F.ge_eq]; simp
  iSup_ge_eq_top := by simpa using congrFun F.iSup_ge_eq_top i
  iInf_ge_eq_bot := by simpa using congrFun F.iInf_ge_eq_bot i

variable (F G : Score (∀ i, L i)) (i : ι) (f : ∀ i, Score (L i))

@[simp] theorem coord_pi : (pi f).coord i = f i := rfl
@[simp] theorem pi_coord : pi (fun i => F.coord i) = F := rfl

@[simp] theorem ge_coord (t : ℝ) : (F.coord i).ge t = F.ge t i := rfl

@[simp] theorem ge_pi (t : ℝ) : (pi f).ge t = fun i => (f i).ge t := rfl

@[simp] theorem gt_coord (t : ℝ) : (F.coord i).gt t = F.gt t i := by simp [gt]

@[simp] theorem gt_pi (t : ℝ) : (pi f).gt t = fun i => (f i).gt t :=
  funext fun i => ((pi f).gt_coord i t).symm

theorem le_iff_coord : F ≤ G ↔ ∀ i, F.coord i ≤ G.coord i := forall_comm

theorem coord_ext {F G : Score (∀ i, L i)} (h : ∀ i, F.coord i = G.coord i) : F = G :=
  congrArg pi (funext h)

theorem coord_monotone : Monotone (coord (L := L) i) := fun _ _ h t => h t i

@[simp] theorem coord_constant (c : ℝ) :
    (constant c : Score (∀ i, L i)).coord i = constant c := by
  ext t
  simp only [ge_coord, ge_constant]
  split <;> rfl

@[simp] theorem coord_zero : (0 : Score (∀ i, L i)).coord i = 0 := coord_constant ..

@[simp] theorem coord_ind (x : ∀ i, L i) : (ind x).coord i = ind (x i) := by
  ext t
  simp only [ge_coord, ge_ind]
  split_ifs <;> rfl

theorem inRange_iff_coord {a b : ℝ} :
    F.InRange a b ↔ ∀ i, (F.coord i).InRange a b := by
  rw [InRange, le_iff_coord, le_iff_coord]
  simp only [coord_constant, InRange, forall_and]

@[simp] theorem inRange_pi {a b : ℝ} :
    (pi f).InRange a b ↔ ∀ i, (f i).InRange a b :=
  (pi f).inRange_iff_coord

@[simp] theorem coord_map (φ : ℝ → ℝ) (h : Monotone φ) :
    (F.map φ h).coord i = (F.coord i).map φ h :=
  ext_gt fun _ => by simp [gt_map]

@[simp] theorem coord_scale (t : ℝ) :
    (F.scale t).coord i = (F.coord i).scale t := F.coord_map ..

@[simp] theorem coord_addConst (t : ℝ) :
    (F.addConst t).coord i = (F.coord i).addConst t := F.coord_map ..

variable [Finite ι] [∀ i, Ranked (L i)] [∀ i, CutOK (L i)]

@[simp] theorem coord_sup : (F ⊔ G).coord i = F.coord i ⊔ G.coord i := rfl

@[simp] theorem coord_inf : (F ⊓ G).coord i = F.coord i ⊓ G.coord i := rfl

@[simp] theorem coord_map2 (φ : ℝ × ℝ → ℝ) (h : Monotone φ) :
    (F.map2 G φ h).coord i = (F.coord i).map2 (G.coord i) φ h :=
  ext_gt fun _ => by simp [gt_map2]

@[simp] theorem coord_add : (F + G).coord i = F.coord i + G.coord i := F.coord_map2 ..

end OAI.NumberTheory.Langlands.Score
