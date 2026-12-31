module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Showtime

/-! # Writing a prism as music -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open scoped Ac

open _root_.CategoryTheory Recording

variable {R : Route} {h : Colors (R.X 0)} {P : Partner (R.X 0) R.f}
variable {E : R.LastEdge} {F : Film E P h}
variable {D : Ac.{0}} [Tensor D] [Abel D] [Measured D]


variable {A : Blend R} {g : Prism R (E.L.obj A.val)}
variable {W U V : (R.X 1).Act} {N : (R.X 0).Act}
variable {K L : Type} [Fintype K] [Fintype L]


structure Pitch (E : R.LastEdge) (A : Blend R) (U : (R.X 1).Act) where
  l : A.val ⟶ R.γ.obj U
  m : Mask E

abbrev Pitch.note (a : Pitch E A U) : Note E U := ⟨A,a.l,a.m⟩

/-- Single note represents detecting z membership. -/
def ExactBeat (g : Prism R (E.L.obj A.val)) (w : Pitch E A W) : Prop :=
  let Q := R.Q 0
  let d := w.note.span
  g.κ ≫ d = 0 ∧ Q.rk R.f g.κ + Q.rk R.f d = Q.r R.f (E.L.obj A.val)

/-- Each signed component heard in z. -/
def SignedBeat (c : E.S.obj U ⟶ N) (a : ↥g.code → Pitch E A U) (δ : ℝ) : Prop :=
  let Q := R.Q 0
  ∃ i : g.X ⟶ N, Q.rk R.f i = Q.r R.f g.X ∧
    ∀ s : ↥g.code, Q.rk R.f
      (g.h ≫ g.x.p.sign s.1 ≫ i - g.κ ≫ (a s).note.span ≫ c) ≤ δ

/-- Both kinds of note requests. -/
def Music (F : Film E P h) (g : Prism R (E.L.obj A.val))
    (n k : ℕ) (p ε : ℝ) : Prop :=
  ∃ (W U : (R.X 1).Act) (N : (R.X 0).Act) (c : E.S.obj U ⟶ N) (w : Pitch E A W)
    (a : ↥g.code → Pitch E A U),
    ExactBeat g w ∧ SignedBeat c a ε ∧
    Live F (𝟙 (E.S.obj W)) (· = w.m) k 1 p ε ∧
    Live F c (fun m => ∃ s, m = (a s).m) k (n+n) p ε

end OAI.NumberTheory.Langlands.LatticeModifications.Replay
