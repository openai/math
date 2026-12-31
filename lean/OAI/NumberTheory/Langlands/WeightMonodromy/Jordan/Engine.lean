module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Program
public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Seal
public import OAI.NumberTheory.Langlands.Tile.Erase

/-!
# Core engine statements

Extraction on one or two atlas networks.

* One-scale: at the last arena can find a state with seal.
  We use this also to prove a rank comparison. In particular
  we get visibility for arbitrary final requests.
* Two-scale: low vertices accord under erasure readings. We can
  ask for an extra body constraint in the final visibility test,
  if a large-scale calculation provides that constraint.

Proof assumes `Issuance` (recovery) as separate proof block;
close in EngineClosure.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

variable {S : Spindle} {d : Dial} {t u : Tape S d} {a b : Run}
variable {J J' : Type} [Fintype J] [Fintype J'] {I : Tags}

def Program.eraser (p : Program t a) (i : S.ι) : Read t.paper (a.L (p.low i)) :=
  fun n w => (t n).lo.erase (d.κ n) (p.col i n w)

/-- Arithmetic compatibility of tapes and programs. In particular, the larger
tape's prefix is the whole smaller tape; adding this prefix to a low negative
erasure gives the corresponding positive erasure of the smaller tape. -/
structure Interlocks (k : Cord a b) (r : Reduction u.pad t.pad)
    (p : Program t a) (q : Program u b) : Prop where
  pref : r.pullK ⊥ = u.pref
  fee (a : ℕ) : r.fee (t.upgrade a) = u.fee a
  low (i) : ∃ f, k.Low (q.low i) (p.low i) f ∧
    ∀ n w (m : Model u.paper n),
      coneAdd (m.book (dark (q.eraser i) n w))
          (m.book ((u n).hi.pre (d.κ n) S.ι).point) =
        m.book (lit (r.pre (along f (p.eraser i))) n w)


/-- Closed under adding passive words. -/
def Tape.Active (t : Tape S d) (A : Pack t.pad I) : Prop :=
  ∀ n i x y, x ∈ A n i → x + (t n).passive y ∈ A n i

/-- Post a body from the large network to the small one.

The requirement concerns payloads *in the vault* (also constrained to zero
passive coordinates). The body itself is active.
-/
def Posts (k : Cord a b) (r : Reduction u.pad t.pad)
    (q : Program u b) (f : Request a J) (f' : Request b J')
    (A : Pack t.pad f.tag) : Prop :=
  Soft A ∧ t.Active A ∧
    ∃ g, k.Late f'.base f.base g ∧
      u.vault (q.payload f') ≤ r.pull (along g (t.vault A))

/-- No significant prefix loss for some tag. -/
def Tape.Reveals (t : Tape S d) (A : Pack t.pad I) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ n i,
    Visible (t n).hi.top (δ * d.n n) (A n i : Set ((t n).W))

/-- Small regime: flush (prefix and short prefix coincide), total entropy limited. -/
structure SmallScale (t : Tape S d) : Prop where
  flush : t.Flush
  modest : Modest t.paper

/-- End result with seal. -/
structure Program.Won (p : Program t a) {T : Tube.{0}} (X : Late T t.pad a)
    (z : Pt T) (m : ℕ) (ρ : H) : Prop where
  issued : p.Issued X 0 z ρ
  proof : Seal X.root t.pref t.base z m ρ


def SmallWin : Prop :=
  ∀ {S : Spindle} {d : Dial} {t : Tape S d} {a : Run} {G : Track},
  SmallScale t → ∀ (X : SmallNet G t.pad a) (p : Program t a),
    ∃ z m ρ, p.Won X.dest z m ρ

def WinVisibility : Prop :=
  ∀ {S : Spindle} {d : Dial} {t : Tape S d} {a : Run} {T : Tube.{0}}
    {X : Late T t.pad a} {p : Program t a},
    SmallScale t → X.Matched →
    ∀ {z m ρ}, p.Won X z m ρ →
      ∀ {J : Type} [Fintype J] (f : Request a J),
        t.Reveals (p.payload f)

def ReturnEngine : Prop :=
  ∀ {S : Spindle} {d : Dial} {t u : Tape S d} {a b : Run} {G : Track}
    {X : SmallNet G t.pad a} {Y : LargeNet G u.pad b}
    {p : Program t a} {q : Program u b} {k : Cord a b} {r : Reduction u.pad t.pad},
    SmallScale t → Coupled k r X Y → Interlocks k r p q →
      ∀ {J J' : Type} [Fintype J] [Fintype J'] {f : Request a J} {f' : Request b J'}
        {A}, Posts k r q f f' A →
        t.Reveals (p.payload f ⊓ A)

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan
