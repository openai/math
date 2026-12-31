module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Surface

/-!
# The split gallery (addresses for variation)

A single universal address pool carries
* base covariance,
* variation coupling,
* permanent anchor flag with optional bonus.

For any number of positions, the same pool at each position with
zero base covariance between positions (no restriction on the Hermitian
parameter: off-block covariance can still be relevant for variation).
A `Book` places a machine at addresses in this gallery. It must have
exactly one spread pin at each permanent site in use. Unmarked anchors
do not have a permanent pin.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N}
variable {m n d l : Machine D.P} {E F : N} {A B : Shape} {ι κ τ : Type}

abbrev Bonus (N : Ac.{0}) [Abel N] [Measured N] := {E : N // 0 < len N E}

namespace Arc

variable (D)

/-- One permanent pin. -/
def staple (c : Bonus N) : Plug D.P .leaf :=
  (D.meter.realize ((1/2 : ℝ) • M.eye _) c.val c.prop).choose

lemma staple_props (c : Bonus N) :
    D.L.spread (D.staple c).stamp = true ∧
    D.L.query (D.staple c) = (1/2 : ℝ) • M.eye _ ∧
    D.L.bonus (D.staple c).stamp = len N c.val ∧
    Meter.Attached D.S (D.staple c).stamp c.val :=
  (D.meter.realize _ _ c.prop).choose_spec

abbrev tab (c : Bonus N) (i : A.pos) : Plug D.P A :=
  Plug.plug ⟨fun _ => i, fun _ _ _ => rfl⟩ (D.staple c)


/-- All pins are single-anchor spread tabs at exactly the specified permanent indices.
-/
structure Stack (m : Machine D.P) (p : m.A.pos → Bool) (c : m.A.pos → Bonus N) where
  loc : m.pins.pos ↪ m.A.pos
  range (a) : p a = true ↔ a ∈ Set.range loc
  lab (j) : m.pins.lab j = D.tab (c (loc j)) (loc j)

end Arc

/-- One stationary address space for all slots. -/
structure Gallery (D : Arc M N) extends M.Pool (M.Mat × Bonus N)

abbrev Gallery.Site (g : Gallery D) (ι : Type) := ι × g.Addr

structure Book (g : Gallery D) (ι : Type) (m : Machine D.P) where
  site : m.A.pos ↪ g.Site ι
  stack : D.Stack m (fun i => g.perm (site i).2) (fun i => (g.v (site i).2).2)

variable {g : Gallery D}

namespace Book
variable (b : Book g ι m)

abbrev pos (i) := (b.site i).1

abbrev adr (i) := (b.site i).2

abbrev p (i) := g.perm (b.adr i)

abbrev u (i) := (g.v (b.adr i)).1

abbrev c (i) := (g.v (b.adr i)).2

open Classical in
/-- Basepoint. -/
def X : M.Sq m.A.pos := of fun i j =>
  if b.pos i = b.pos j then g.X (b.adr i) (b.adr j) else 0

open Classical in
/-- Variation coupling. -/
def aim : M.Rect m.A.pos ι := of fun i x => if b.pos i = x then b.u i else 0

/-- Hermitian chart. -/
def swing [Fintype ι] (Y : M.Sq ι) : M.Sq m.A.pos :=
  b.X + M.sandwich b.aim Y


abbrev reindex (e : ι ↪ κ) : Book g κ m :=
  ⟨b.site.trans (e.prodMap (.refl _)), b.stack⟩

def support : Set (g.Site ι) := Set.range b.site

/-- Inclusion along a machine embedding. -/
def Into (b' : Book g ι n) (i : m.Emb n) : Prop :=
  ∀ a, b'.site (i.a a) = b.site a

end Book
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
