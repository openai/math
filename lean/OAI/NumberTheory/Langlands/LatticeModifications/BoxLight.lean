module

public import OAI.NumberTheory.Langlands.LatticeModifications.BoxWindow
public import OAI.NumberTheory.Langlands.LatticeModifications.Sliver

/-!
# Display of bills

Request a sliver of the through window with Boolean spectral cuts.
The guarantee needs full rank at some positive aperture. All smaller
jet apertures are then marked exactly through the sliver.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands


open scoped Ac

universe u
variable {I : Type u} {U : UFrame I} {J : Type} {V : UFrame J}
  {P : Depot J} {v : Viewport U} [Serre.Available.{u}]
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LocalCore (C i)]
  [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  [∀ i, Subsingleton (Eval (C i))]
  {X Y Z : Aerial C} {d : ℕ}

open Crystal

/-- A further magnification. We pin the indexing type in the service
API for simplicity. It can accommodate two nested sliver parameters. -/
structure BoxLight (κ : Type) [Fintype κ] where
  W : UFrame (ℕ × ℕ)
  [ci : W.CI]
  e : Sliver W
  Q : Aperture κ

attribute [instance] BoxLight.ci

namespace BoxWindow

structure Ticket (x : BoxWindow V P v X d) where
  d_pos : 0 < d
  density_pos : 0 < x.density
  B : ℝ
  B_pos : 0 < B
  H : ℝ
  H_pos : 0 < H
  a : (X.outer V).Watt
  t : P.Table
  floor : a.target.Pic (v.outer V)
  load (p) : t.deposit V (x.flags a) p t.cash ≤ floor
  full :
    H * (x.density * (B ^ d / d.factorial)) ≤
      gap (t.deposit V (x.flags a) B (H + t.cash)) floor

def Ticket.image {x : BoxWindow V P v X d} (r : x.Ticket) (p : ℝ) :=
  r.t.deposit V (x.flags r.a) p (r.H + r.t.cash) ⊔ r.floor

variable {κ : Type} [Fintype κ]

structure Photos (b : BoxLight κ) (x : BoxWindow V P v X (Fintype.card κ)) where
  screen (r : x.Ticket) : b.e.Leaf (v.outer V) r.a.target κ
  u (r) : (screen r).u = x.density
  B (r) : (screen r).B = r.B
  shows (r : x.Ticket) : b.e.ShowsMarks (v.outer V) r.a.target (screen r)
    r.floor.val (r.image r.B).val (fun p => (r.image p).val)

variable [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]

variable {b : BoxLight κ} {x : BoxWindow V P v X (Fintype.card κ)}
  {y : BoxWindow V P v Y (Fintype.card κ)} {z : BoxWindow V P v Z (Fintype.card κ)}

def Snap (T : Set Tolerance) (u : Photos b x) (w : Photos b y) (l : Photos b z)
    (s : Aerial.Sends (X.outer V) (Y.outer V) (Z.outer V)) :=
  ∀ (r : x.Ticket) (q : y.Ticket) (p : z.Ticket),
    r.H = p.H → q.H = p.H → p.B = r.B + q.B →
    Depot.Table.Adds r.t q.t p.t →
    ∀ (f : r.a.gain.Feeds q.a.gain p.a.gain),
    let s' := s.watt r.a q.a p.a f
    (s'.split (v.outer V)).Sees r.floor q.floor p.floor →
    Sliver.Negatives b.Q T s' (u.screen r) (w.screen q) (l.screen p)

end BoxWindow

end OAI.NumberTheory.Langlands.LatticeModifications
