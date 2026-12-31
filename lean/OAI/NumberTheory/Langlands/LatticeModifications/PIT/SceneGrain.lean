module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Loom
public import OAI.NumberTheory.Langlands.DG.Graph.QuiverBox

/-! # Seed word syntax -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter DG
open scoped Ac

variable {I : Type}

/-- A seed word has a declared rational width, and an auxiliary.
Always a **single** word. -/
@[ext]
structure Grain (N : I → Ac.{0}) where
  w : I → Tokens
  width : Col → ℚ
  aux : ∀ i, N i

namespace Grain

variable {N : I → Ac.{0}} (x : Grain N)

def atom (i : I) : Atom (N i) Grade := ⟨deg (x.w i), x.aux i⟩

def box : Batch N := Batch.word x.w x.aux

def year (i : I) := (x.w i).width

def sheet {D : Type} (d : D) : Sheet N D :=
  ⟨x.box, ⟨x.width, x.year, d⟩⟩

def byWire (X : ∀ i, N i) : Grain N :=
  ⟨fun _ => ∅, 0, X⟩

section tensor
variable [∀ i, Tensor (N i)]

def wr (X : ∀ i, N i) : Grain N :=
  { x with aux i := x.aux i ⊗ₒ X i }

def wl (X : ∀ i, N i) (y : Grain N) : Grain N :=
  { y with aux i := X i ⊗ₒ y.aux i }

instance : One (Grain N) := ⟨byWire (fun _ => tUnit _)⟩

instance : Mul (Grain N) :=
  ⟨fun a b => ⟨fun i => a.w i ∪ b.w i, a.width + b.width,
    fun i => a.aux i ⊗ₒ b.aux i⟩⟩

end tensor

end Grain

variable {M : Machine I}

/-- Bare seed arrow syntax before imposing licensing. No mask dependence. -/
def Shoot (M : Machine I) (a b : Grain M.N) :=
  ∀ i, Ent (M.R i) (M.bench i).A (a.atom i) (b.atom i)

namespace Shoot

variable {a b c : Grain M.N}

instance : AddCommGroup (Shoot M a b) :=
  inferInstanceAs (AddCommGroup (∀ _, Ent _ _ _ _))

def val (f : Shoot M a b) (i : I) : Ent (M.R i) (M.bench i).A (a.atom i) (b.atom i) :=
  f i

def mx (f : Shoot M a b) : MX M a.box b.box :=
  fun i _ _ _ => f.val i

def Same (U : UFrame I) (f g : Shoot M a b) : Prop :=
  ∀ᶠ i in U.f, f.val i = g.val i

def id (M : Machine I) (a : Grain M.N) : Shoot M a a :=
  fun _ => Ent.id _ _ _

def seq (f : Shoot M a b) (g : Shoot M b c) : Shoot M a c :=
  fun i => Ent.seq (f.val i) (g.val i)

def fromWire (M : Machine I) (a b : Grain M.N) (h : a.w = b.w)
    (f : ∀ i, (M.bench i).Arr (a.aux i) (b.aux i)) : Shoot M a b :=
  fun i => Ent.ofEq _ _ (congrArg deg (congrFun h i)) (f i)

end Shoot

/-- Usual recipe for a bare seed graph on a supply of words. -/
structure Hedge {I : Type} (M : Machine I) where
  st : Station I
  roles : Roles I
  region : Region M
  guard : Guard M := Guard.any M

namespace Hedge

variable (H : Hedge M)

/-- Permitted vertex. -/
structure Grown (a : Grain M.N) : Prop where
  usage : Usage H.st.U H.st.K H.st.F H.roles a.w
  width : HasWidth H.st.U H.st.F a.w a.width
  bound : ∃ c, ∀ᶠ i in H.st.U.f, (M.bench i).rank (a.aux i) ≤ c

variable {a b : Grain M.N}

/-- Permitted bare arrow. Width order required **at current widths**. -/
structure Legal (f : Shoot M a b) : Prop where
  width : ∀ᶠ i in H.st.U.f, a.year i ≤ b.year i
  supports : ∀ᶠ i in H.st.U.f, (M.bench i).s.Supports (H.region i) (f.val i).arr
  accepts : ∀ᶠ i in H.st.U.f, H.guard.accepts i (f.val i)

/-- Type of bare arrows. -/
@[ext]
structure Arrow (a b : Grain M.N) where
  shoot : Shoot M a b
  legal : H.Legal shoot

end Hedge

/-- Bare seed graph in a hedge. Allow redundant indices. -/
structure Grove (M : Machine I) where
  hedge : Hedge M
  V : Type
  grain : V → Grain M.N

namespace Grove

def Good (G : Grove M) : Prop :=
  ∀ a, G.hedge.Grown (G.grain a)

abbrev edge (G : Grove M) (a b : G.V) : Type :=
  G.hedge.Arrow (G.grain a) (G.grain b)

abbrev graph (G : Grove M) : Graph :=
  ⟨G.V, G.edge⟩

end Grove

def Hedge.grove (H : Hedge M) : Grove M where
  hedge := H
  V := {a // H.Grown a}
  grain a := a

theorem Hedge.good (H : Hedge M) : H.grove.Good := fun a => a.property


/-- Right factor of the seed graph. Arrows go against effective differences. -/
abbrev relief {D : Type} [AddCommGroup D] (eff : D → Prop) : Graph where
  Obj := D
  edge d e := PLift (eff (d - e))

namespace relief

variable {D E : Type} [AddCommGroup D] [AddCommGroup E]
variable (eff : D → Prop)

def add (c : D) : Graph.Map (relief eff) (relief eff) where
  obj d := d + c
  map e := ⟨by rw [add_sub_add_right_eq_sub]; exact e.down⟩

def reindex {eff : D → Prop} {ef : E → Prop} (f : D →+ E)
    (h : ∀ d, eff d → ef (f d)) : Graph.Map (relief eff) (relief ef) where
  obj := f
  map e := ⟨by rw [← f.map_sub]; exact h _ e.down⟩

end relief

namespace Grove

variable (G : Grove M) {D : Type} [AddCommGroup D] (eff : D → Prop)

/-- Seed graph, with yaw. -/
abbrev seeds := G.graph.box (relief eff)

def sheet (x : G.V × D) := (G.grain x.1).sheet x.2

def shoot {x y} : (G.seeds eff).edge x y → Shoot M (G.grain x.1) (G.grain y.1)
  | .horizontal e _ => e.shoot
  | .vertical _ _ => .id _ _

def mx {x y} (e : (G.seeds eff).edge x y) :
    MX M (G.sheet x).box (G.sheet y).box :=
  (G.shoot eff e).mx

end Grove

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
