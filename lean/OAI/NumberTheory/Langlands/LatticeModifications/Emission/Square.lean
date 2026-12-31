module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.SquareLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EnlargeLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Hall
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.AlbumLoan
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Rows
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Coat
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Show.Welcome

/-!
# Naturality of enlargement
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open Supply PIT _root_.Filter Years Theme.Show

variable [DayLaw] [EnlargeLaw] [SealLaw] [CastLaw] [CanvasLaw] [HallLaw] [BareLaw]
variable [AlbumLaw] [Price.InitialAPI] [Lab.BookLaw]

theorem giveEnlargeSquareLaw : EnlargeSquareLaw where
  emit := by
    intro _ K _ I S x U a b J T y V a' b' f p q s F m n r w v k i j c
    exact ((bareDrift K c).toBell.loan_square
      (R := wardrobe a b) (R' := wardrobe a' b') i j rfl
      (w.loan i.src j.src c) (v.loan i.tgt j.tgt c)
      (admits_here ..) (.of_forall fun _ => .refl _) (.of_forall fun _ => .refl _)).flip
  echo := by
    intro _ K _ I S x U a b J V f p s F m w i j c
    exact ((bareDrift K c).loan_echo (R := wardrobe a b) i j
      (w.loan i.src j.src c) ((w.pull f).loan i.tgt j.tgt c) (admits_here ..)).flip
  scan := by
    intro _ K _ I S x U a b L W H Z π p s F m w i j c
    let R := wardrobe a b
    let g := fun l => (x.pull (π.piece l)).enlarge (Z l)
      (a.pull (π.piece l)) (b.pull (π.piece l)) c F (m.pull (π.piece l))
    have v : Lab.Window W (R.out.repeatBook π F m c).A
        (orth F) (F.route F) := by
      rw [F.route_self]
      exact .id ..
    have h : ∀ᶠ l in W.f, (R.pull (π.piece l)).Loan (Z l) c F (m.pull (π.piece l))
        F (m.pull (π.piece l)) 1 (g l) := by
      filter_upwards [w.rows π,i.rows,j.rows] with l wl il jl
      exact wl.loan il jl c
    exact ⟨v.cheap (AlbumLaw.archive c i).inStock (AlbumLaw.archive c j).inStock
        tendsto_const_nhds (h.mono fun _ r => r.passport),
      ((w.loan i.full j.full c).scan (r := fun _ => 1) (g := g)
        i j ⟨1,one_pos,tendsto_const_nhds⟩ h v).w⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
