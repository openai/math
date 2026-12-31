module

public import OAI.NumberTheory.Langlands.Panel.PanelBundle
public import OAI.NumberTheory.Langlands.Panel.PanelRescale
public import OAI.NumberTheory.Langlands.Panel.PanelLeft

/-! Normalizing bundles. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Panel

variable {Ω Ω' : Type}

@[instance_reducible]
def Bundle.normalize (B : Bundle Ω) (hX : 0 < len B.C B.X) (hr : 0 < B.panel.rate)
    (rate : ℝ) (hrate : 0 < rate) : Normal Ω rate where
  C := B.C.rescale _ (inv_pos.mpr hX)
  D := B.D.rescale _ (inv_pos.mpr hX)
  panel := (B.panel.rescale _ _).retime _ (Real.sqrt_pos_of_pos (div_pos hrate hr))
  X := B.X
  len_X := inv_mul_cancel₀ hX.ne'
  rate_eq := by
    rw [rate_retime, rate_rescale, Real.sq_sqrt (div_pos hrate hr).le, div_mul_cancel₀ _ hr.ne']

@[instance_reducible]
def Normal.left {rate} (B : Normal (Ω × Ω') rate) : Normal Ω rate where
  C := B.C
  D := B.D
  panel := B.panel.left
  X := B.X
  len_X := B.len_X
  rate_eq := B.rate_eq

variable {C D : Ac.{0}} [Abel C] [Measured C] [Abel D] [Measured D] [LengthComplete D]
variable [BookAPI]

theorem book_left_apply (P : Panel (Ω × Ω') C D) (X : C) (z : BookPoint Ω) :
    P.left.book X z = (P.book X).left z := by
  rw [Book.left_apply]
  exact Score2.ext (funext fun t => by rw [ge_book, slice_left, ge_book])

theorem sparse_left [Finite Ω] [Nonempty Ω] [∀ Y : D, CAT0Cone (Score2 (Sb Y))]
    (h : SparsePadding.{0}) (P : Panel (Ω × Book.Pad Ω) C D) : P.left.Sparse := by
  intro X r s
  rw [book_left_apply, book_left_apply, book_rate, rate_left]
  simpa only [Book.rate_left, book_rate] using h (P.book X) r s

end OAI.NumberTheory.Langlands.Panel
