module

public import OAI.NumberTheory.Langlands.Plaque
public import OAI.NumberTheory.Langlands.LatticeModifications.View
public import OAI.NumberTheory.Langlands.AG.SmoothModel

/-!
# Reading on Jouanolou-enhanced EG tests
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox

open Set _root_.CategoryTheory AG Space

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  {S : Shape R} {i : R.I} {a : ℕ}

variable [JetOrientation R.p R.k R.n R.E]
  [ChainOrientation R.p R.k R.n R.E] [MarkerOrientation R.p R.k R.n R.E]

variable (L : SlotLevel (S.profile i).word)

abbrev depth := S.dim + jetDim R.n R.E L.l

abbrev total : Strip L ⟶ latSpace R.p R.k R.n R.E :=
  mark L ≫ far L

variable {T : Space R.k} (t : T ⟶ latSpace R.p R.k R.n R.E)

abbrev host := pb (far L) t
abbrev site := pb (total L) t

variable [Good T] [Good (site L t)]

/-- Evaluation with both the room and test orientations. This means:
first the calibrated class over lattice space, then evaluation on test.
Equivalently: applying `interpret` to the orientation of host. -/
def see (b : CH T) (x : Bundle S i L.a) : CH (site L t) :=
  ((roomOrient L).thenAs (interpret L x) rfl).act (pb.isPullback (total L) t) b

/-- Calibrated cycle interpretation at any sufficiently high EG approximation
(“sufficient” includes dimension index condition explicitly here; use at jet level
`L.s` so the pullbacks are the mixed spaces). -/
structure Mixed : Prop where
  rich (l : ℕ) (hl : 0 < l) (N : ℤ) :
    ∃ D : View R.p R.k R.n R.E, D.l = l ∧ D.r.High N
  lifts (D : View R.p R.k R.n R.E) : ∃ t, D.Lifts t
  duality (D : View R.p R.k R.n R.E) : ∃ (_ : Good D.S) (b : CH D.S), Duality b D.m
  law (D : View R.p R.k R.n R.E) {N : ℤ} (hi : D.r.High N) {t} (h : D.Lifts t) :
    SmoothModel R.p (host L t) (D.d + D.j + depth L) ∧
    Good (host L t) ∧ Good (site L t) ∧
    ∀ [Good D.S] [Good (host L t)] [Good (site L t)] {b : CH D.S}, Duality b D.m →
      Duality ((roomOrient L).act (pb.isPullback _ t) b) (D.m + depth L) ∧
      ∀ j : ℤ, j < N →
        Set.BijOn (see L t b) {x | Bundle.Order x j} (grade (site L t) (D.m + depth L - j))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox
