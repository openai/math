module

public import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Scheme.Canvas
public import OAI.NumberTheory.Langlands.LatticeModifications.Vacuum

/-!
# Banks of badges

For swapping out a possibly packaged fastest factor, use a belt of
ordinary badges of equal width, between this badge and all the slower
badges in actual use. Substitution doesn't require the fastest badge
to be a standalone marker.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hourglass

open Supply Vacuum Dust Easel Filter

/-- The actual pigment inventory (including grain badges). -/
def actual (S : Scheme) (d : Draft) (T : Tray) : Badges :=
  T.kit.tokens.biUnion fun t => (S.brush (dials d) t).badges

structure First (T : Tray) (X : Badges) (β : Badge) : Prop where
  mem : β ∈ X
  wins : ∀ x ∈ X, x ≠ β → T.slower x β

structure Belt where
  n : ℕ
  bead : Fin n → Badge

instance : Inhabited Belt := ⟨⟨0, Fin.elim0⟩⟩

def Belt.all (b : Belt) : Badges := Finset.univ.image b.bead

/-- Belt just slower than β. -/
structure Slack (S : Scheme) (d : Draft) (T : Tray) (b : Belt) (β : Badge) : Prop where
  count : b.n = (dials d).v
  inj : Function.Injective b.bead
  mem : ∀ j, b.bead j ∈ T.badges
  col : ∀ j, (b.bead j).col = S.col
  width : ∀ j, (b.bead j).q = mesh d.n / b.n
  fresh : ∀ j, b.bead j ∉ actual S d T
  below : ∀ j, T.slower (b.bead j) β
  above : ∀ j, ∀ x ∈ actual S d T, T.slower x β → T.slower x (b.bead j)

def Rich (S : Scheme) (d : Draft) (T : Tray) : Prop :=
  ∀ β ∈ actual S d T, ∃ b, Slack S d T b β

end OAI.NumberTheory.Langlands.LatticeModifications.Hourglass
