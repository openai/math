module
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Bobbin
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Call

/-!
# Reading at marked words

Bundling the annual pricing parameters. A filament is an individual word
with a marker and width, ready to use if an amber.

Filaments at different stations of a slot pair can also be stitched
together (when using marks matched from a joint mark).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris

open Custodian PIT Pillar Supply Filter

variable {I : Type} {M : Machine I} {p : Lamps M}
  {h : Holders p} {s : Station I}

structure Filament (I : Type) where
  a : I → Tokens
  m : I → Marker
  x : Qty

abbrev Filament.Red (F : Filament I) (s : Station I) :=
  Amber s F.x F.a F.m

def Filament.pair (F G : Filament I) (m : I → Marker) : Filament I :=
  ⟨fun i => F.a i ∪ G.a i, m, F.x + G.x⟩

/-- Covers two slot groups and sharing a marker. -/
structure Duet (s : Station I) (S T : Finset ℕ) (F G : Filament I) (m : I → Marker) : Prop where
  west : F.Red (s.onSlots S)
  east : G.Red (s.onSlots T)
  left : Slots.markers m S = F.m
  right : Slots.markers m T = G.m
  marker : ∀ᶠ i in s.U.f, (m i).For s.F
  gate : ∀ᶠ i in s.U.f, s.Gate (m i)

structure Atlas (s : Station I) (h : Holders p) where
  D : Deck s.U
  c : I → Vacuum.RateCard
  b : Books h.gears
  W : ℝ

namespace Atlas

variable (A : Atlas s h) {Z : Type*}

abbrev restrict (S : Finset ℕ) : Atlas (s.onSlots S) h :=
  ⟨A.D,A.c,A.b,A.W⟩

abbrev d := desk s.U h A.W

abbrev wire (F : Filament I) : Cord A.d :=
  word s.U h A.W F.a (s.unit F.m)

abbrev bob (F : Filament I) : Bobbin (A.wire F) F.a :=
  straight s.U h A.W F.a (s.unit F.m)

abbrev stitch (F G : Filament I) : Bobbin (A.wire F * A.wire G) (fun i => F.a i ∪ G.a i) :=
  stitched s.U h A.W F.a G.a _ (s.unit F.m) (s.unit G.m)

abbrev fee (z : Booklet h A.b Z) (F : Filament I) :=
  (A.bob F).arm z A.D.epoch id

abbrev joint (z : Booklet h A.b Z) (F G : Filament I) :=
  (A.stitch F G).arm z A.D.epoch id

/-- Wire multiplication, even without slot separation. -/
abbrev mul (F G H : Filament I) : (A.wire F * A.wire G).Arr (A.wire H) :=
  fun i => (M.book i).mul (F.a i) (G.a i) (H.a i)

/-- Standing hypothesis. -/
structure Valid : Prop where
  instruments : Instruments s.U h A.W
  printing : Printing s A.D A.c A.b
  pad : 0 ≤ s.pad
  trim : ∀ C, RoleSpare s.U C → s.trim C

abbrev Imprint (z : Booklet h A.b Z) :=
  z.Imprint s A.D A.c A.W

open scoped Topology

structure Reads (U : I → Tokens) (x : s.F → ℝ) : Prop where
  page : ∀ᶠ i in s.U.f, payOK s.F (A.D.tray i) (U i).pay
  width : Tendsto (fun i => s.here (U i).pay.width) s.U.f (𝓝 x)

/-- Wound on a word of known width. -/
structure Readable (z : Booklet h A.b Z) {X : Cord A.d} {U : I → Tokens}
    (w : Bobbin X U) (x : s.F → ℝ) : Prop
    extends w.Mounted z A.D.epoch, A.Reads U x

/-- Square hypothesis on a pair of slot groups. -/
structure Split (S T : Finset ℕ) (x y : Booklet h A.b Z)
    (z : Booklet h A.b (Z × Z)) : Prop where
  bisects : Bisects s S T
  west : (A.restrict S).Imprint x
  east : (A.restrict T).Imprint y
  joint : A.Imprint z
  square : ∀ᶠ t in s.U.f, ∀ α β γ,
    payOK (s.onSlots S).F (A.D.tray t) α →
    payOK (s.onSlots T).F (A.D.tray t) β →
    payOK s.F (A.D.tray t) γ →
    CatWords α β γ →
    let V := A.D.epoch.inn t
    (x.wallet V α).Square (y.wallet V β) (z.wallet V γ)
      (A.b.mul α β γ) Prod.fst Prod.snd

end Atlas
end OAI.NumberTheory.Langlands.LatticeModifications.Iris
