module

public import OAI.NumberTheory.Langlands.LatticeModifications.Switchgear
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Production
public import OAI.NumberTheory.Langlands.LatticeModifications.Bright.Compass

/-! # Price licence and bonus seed payments at paid stations -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill

open _root_.CategoryTheory

variable {I D ι : Type} [AddCommGroup D] {M : Machine I}
  (B : Playbill M D ι) (o : Office M D) (Y : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Mint B.reader.heart)
  {x y : B.seeds.Obj}

abbrev Multiplier (x y : B.seeds.Obj) :=
  MX M (B.grove.sheet x).box (B.grove.sheet y).box

/-- Fixed yaw, limiting width order. -/
def Across (x y : B.seeds.Obj) :=
  x.2 = y.2 ∧ (B.grove.sheet x).tag.width ≤ (B.grove.sheet y).tag.width

/-- Pays the lease at every live plate. -/
def Leases (f : B.Multiplier x y) :=
  ∀ t, B.roll.live x t → B.roll.live y t →
    (o.lease B.edict.st).pass false (B.plate x t.val) (B.plate y t.val) (B.stampMX f t.val)

def Within (f : B.Multiplier x y) :=
  f.Uses B.edict.st.U B.grove.hedge.region

def pays (f : B.Multiplier x y) (t : B.edict.Packet) :
    B.roll.obj x t ⟶ B.roll.obj y t :=
  B.reader.map _ _ (B.stampMX f t.val)

/-- Frame reading for the actual shadow of seeds. -/
abbrev PrintFrame :=
  (B.roll.post Y.up).Frame ((B.studio.shadow Y).post (B.test.observe Y.metal.C))


/-- Fee action of multiplier in the frame by an arrow of tester
representations. Read simultaneously with all other frame readings. -/
def Performs (p : B.PrintFrame Y) (f : B.Multiplier x y)
    (g : (B.studio.shadow Y).obj x ⟶ (B.studio.shadow Y).obj y) :=
  ∀ t (a : B.roll.live x t) (b : B.roll.live y t),
    ((B.test.observe Y.metal.C).map g).app t ≫ ((p.vertex y).iso t b).hom =
      ((p.vertex x).iso t a).hom ≫ Y.up.map (B.pays f t)

/-- Paid licence: price charter, seed readings (in particular on actual
edges), and even fee action of more multipliers, in particular horizontal
arrows at limiting widths. -/
structure Glint (b : ℕ) : Prop where
  compass : Bright.Compass B.test Y.metal b
  frame : Nonempty (B.PrintFrame Y)
  tail (x : B.seeds.Obj) : B.test.Tail (B.roll.live x)
  unique (g) : B.studio.Draws Y g → Nonempty (g ≅ B.studio.shadow Y)
  across {x y : B.seeds.Obj} (f : B.Multiplier x y) : B.Across x y → B.Leases o f
  edge {x y : B.seeds.Obj} (g : B.seeds.edge x y) : B.Leases o (B.grove.mx _ g)
  packet (x : B.seeds.Obj) {t u : B.edict.Packet} (g : t ⟶ u) : B.roll.live x t → B.roll.live x u →
    (o.lease B.edict.st).pass false (B.plate x t.val) (B.plate x u.val)
      ((B.edict.program.rep g).wl (B.context x).sheet.box)
  bonus {x y : B.seeds.Obj} (p) (f : B.Multiplier x y) :
    B.Within f → B.Leases o f → ∃! g, B.Performs Y p f g

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill
