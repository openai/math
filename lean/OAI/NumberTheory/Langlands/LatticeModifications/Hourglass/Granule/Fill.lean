module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Physical
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Incidence

/-!
# Fillers for the gaps in priority order

Intended property of the priority order: a new badge can sit in the gap
immediately below an actual badge, with the same lane, color and coarse
priority. This uses the unbounded role in a formal chip request, in contrast
to the bounded role in a real token.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Granule

open Supply

/-- Fields of a core request. -/
structure Form where
  token : Token
  part : ℕ
  copyNo : ℕ
  col : Col
  q : ℚ
  deriving Inhabited

namespace Form

def request (a : Form) : Request := .core a.token a.part a.copyNo a.col a.q

def Low (a : Form) : Prop := a.token.addr.role ≤ a.token.addr.n

def badge (a : Form) : Badge := a.request.badge

/-- Change the role, width and copy index to get a filler badge. -/
def fill (a : Form) (q : ℚ) (i : ℕ) : Form where
  token := { a.token with addr.role := a.token.addr.n + 1 + Request.enc a.request }
  part := a.part
  copyNo := i
  col := a.col
  q := q

lemma high (a : Form) (q : ℚ) (i : ℕ) : ¬ (a.fill q i).Low := by
  change ¬ a.token.addr.n + 1 + Request.enc a.request ≤ a.token.addr.n
  omega

lemma badge_inj : Function.Injective badge := by
  rintro ⟨⟩ ⟨⟩ h
  cases Request.badge_injective h
  rfl

end Form

/-- The filler is slower, but faster than anything slower of low role. -/
def Gap : Prop :=
  ∀ (a : Form), a.Low → ∀ q i,
    (a.fill q i).request.priority < a.request.priority ∧
    ∀ (b : Form), b.Low → b.request.priority < a.request.priority →
      b.request.priority < (a.fill q i).request.priority

end OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Granule
