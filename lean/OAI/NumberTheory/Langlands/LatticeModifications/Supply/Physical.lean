module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Deck
public import OAI.NumberTheory.Langlands.LatticeModifications.LatticeModificationsBadge
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Tactic.DeriveCountable

/-!
# Physical realization of tokens

Papers 4/5 (vacuum, transport). Each token in a tray gives ordinary
chips (`base`) plus dust IDs (`dust`). Binary dust variant.
Each dust ID is itself an ordinary increment.
Every chip has an immutable badge, including the exponent in the
microscopic speed. Exponents assigned by a countable order exactly as
suggested in P4 `comparison-models`.

We also keep slow auxiliary chips outside the tokens, in particular
to complete contexts onto an earlier fee ray.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply

/-- Zoom is integral. Each tray sees only countably many microscopes. -/
def zoomMicro (k : ℕ) : Micro where
  M := Real.exp 1 + (k + 1 : ℝ)
  gt := lt_add_of_pos_right _ (by positivity)

def Tray.micro (T : Tray) (b : Badge) : Micro := zoomMicro (T.zoom b.lane)

/-- Finer schedule stripe within a batch (marks assigned at the end). -/
def Token.stripe (t : Token) : ℕ :=
  match t.kind with
  | .mark .. => 2^t.addr.batch - 1
  | _ => t.idx % 2^t.addr.batch

section keys

/-- Use intensity q when positive; 1 otherwise. -/
def asWidth (q : ℚ) : ℚ := if 0 < q then q else 1

abbrev Priority := ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ

/-- Exponent interval (order reversed in the embedding). -/
abbrev ExpRange := Set.Ioo (1/100:ℚ) 1

theorem nonempty_expEmbedding : Nonempty (Priority ↪o OrderDual ExpRange) := by
  have : Countable Priority := inferInstanceAs (Countable (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))
  have : Nontrivial ExpRange := by
    refine ⟨⟨1/2,by constructor <;> norm_num⟩,⟨1/3,by constructor <;> norm_num⟩, ?_⟩
    intro h
    have := congr_arg Subtype.val h
    norm_num at this
  exact Order.embedding_from_countable_to_dense _ _

def expEmbedding : Priority ↪o OrderDual ExpRange := Classical.choice nonempty_expEmbedding

deriving instance Countable for Addr
deriving instance Countable for TokenKind
deriving instance Countable for Token

/-- Token chip request: token, 0=increment or 1=base,
copy, color, width. Auxiliary request: lane, color, width, copy. -/
inductive Request
  | core (t : Token) (part copy : ℕ) (c : Col) (q : ℚ)
  | aux (lane : ℕ) (c : Col) (q : ℚ) (copy : ℕ)
  deriving Countable

namespace Request

def enc : Request ↪ ℕ := Classical.choice (countable_iff_nonempty_embedding.mp inferInstance)

/-- Leave room before token-chip positions for additional reserve requests. -/
def priorityTail (r : Request) : ℕ ×ₗ ℕ :=
  let head := match r with
    | .core t .. =>
        if t.addr.n < t.addr.role then
          2 * (t.addr.role - (t.addr.n + 1))
        else 2 * enc r + 1
    | .aux .. => 0
  toLex (head, enc r)

def priority (r : Request) : Priority :=
  match r with
  | .core t part .. =>
    toLex (t.addr.n+1, toLex (t.addr.batch, toLex
      ((ofLex ((default : Kit).score t)).2, toLex (t.stripe, toLex (part, priorityTail r)))))
  | .aux .. => toLex (0, toLex (0, toLex (0, toLex (0, toLex (0, priorityTail r)))))

def lane : Request → ℕ
  | .core t .. => t.addr.lane
  | .aux k .. => k

def col : Request → Col
  | .core _ _ _ c _ | .aux _ c _ _ => c

def width : Request → ℚ
  | .core _ _ _ _ q | .aux _ _ q _ => asWidth q

def expo (r : Request) : ExpRange := expEmbedding r.priority

def badge (r : Request) : Badge where
  lane := r.lane
  id := enc r
  col := r.col
  q := r.width
  pos := by cases r <;> simp only [width, asWidth] <;> split <;> first | assumption | exact one_pos
  exp := r.expo
  lower := r.expo.2.1.le
  upper := r.expo.2.2.le

end Request

end keys

/-- Width of a mark: negligible even summed over the whole kit. -/
def thin (n : ℕ) : ℚ := ((n+1 : ℚ)*((Lane.history (n+1) n).card+1 : ℚ))⁻¹

def Draft.surplus (d : Draft) (k : ℕ) : ℚ := (d.fee k + 1 : ℚ)⁻¹

def Draft.grain (d : Draft) (k : ℕ) : ℚ := (d.count k : ℚ)⁻¹

namespace Token

def mainMark (t : Token) (k : ℕ) : Badge :=
  (Request.core t 1 0 (t.slot,k) (thin t.addr.n)).badge

/-- Badge of the mark (used when t a mark). -/
def markBadge (t : Token) : Badge :=
  match t.kind with
  | .mark k _ => t.mainMark k
  | _ => default

def base (t : Token) (d : Draft) : Badges :=
  match t.kind with
  | .step k => {(Request.core t 1 0 (t.slot,k) (mesh t.addr.n)).badge}
  | .dust F =>
    F.image fun c => (Request.core t 1 0 c (d.surplus F.card)).badge
  | .mark .. => {t.markBadge}

def grains (t : Token) (d : Draft) : Finset Badges :=
  match t.kind with
  | .dust F =>
    (Finset.range (d.count F.card)).image fun i =>
      F.image fun c => (Request.core t 0 i c (d.grain F.card)).badge
  | _ => ∅

def allBadges (t : Token) (d : Draft) : Badges :=
  t.base d ∪ (t.grains d).biUnion (fun x => x)

end Token

namespace Draft

def encodeBadge : Badge ↪ ℕ :=
  Classical.choice (countable_iff_nonempty_embedding.mp inferInstance)

/-- Pool for budgeting auxiliary widths. -/
def palette (d : Draft) : Badges :=
  ((Lane.history (d.n+1) d.n).biUnion fun t => t.allBadges d) ∪
    (Finset.range d.n).image (Function.invFun encodeBadge)

def auxWidths (d : Draft) : Finset ℚ :=
  d.palette.powerset.image fun s => 1 + ∑ b ∈ s, b.q

end Draft

def Ticket.aux (p : Ticket) : Badges :=
  p.shape.biUnion fun c =>
    p.draft.auxWidths.biUnion fun q =>
      (Finset.range p.draft.n).image fun j => (Request.aux p.name c q j).badge

/-- Also reserve requests through design dial 5, not necessarily slow,
possibly overlapping core badges. For literal unary realizations:
this dial is fresh over a unary design's n, fee 1 and count 1 dials.
-/
def Ticket.reserve (p : Ticket) : Badges :=
  let r := (Finset.range (p.draft.get 5)).preimage Request.enc Request.enc.injective.injOn
  (r.filter fun q => q.lane = p.name ∧ q.col ∈ p.shape).image Request.badge

def Ticket.badges (p : Ticket) : Badges :=
  (p.lane.tokens.biUnion fun t => t.allBadges p.draft) ∪ (p.aux ∪ p.reserve)

def Tray.badges (T : Tray) : Badges := T.biUnion Ticket.badges

def Tray.base (T : Tray) (A : Tokens) : Badges :=
  A.biUnion fun t => t.base (T.lookup t.addr.lane).draft

def Tray.dust (T : Tray) (A : Tokens) : Finset Badges :=
  A.biUnion fun t => t.grains (T.lookup t.addr.lane).draft

end OAI.NumberTheory.Langlands.LatticeModifications.Supply
