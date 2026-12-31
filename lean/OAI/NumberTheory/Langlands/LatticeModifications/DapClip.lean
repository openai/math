module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SceneRetake
public import OAI.NumberTheory.Langlands.DG.Graph.Dap
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Book
public import OAI.NumberTheory.Langlands.BUP.Issue
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Passport

/-! # Partial row map of a clipped seed graph -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Clippings

open DG

variable {I J D : Type} {U : UFrame I} {M : Machine J} {S : I → Type}
  {p : ∀ i, S i → J} (c : Clippings U M p)

/-- Partial raw map to one row. -/
def clip (i : I) : c.grove.graph.Dap (c.row i).grove.graph where
  ok a := (c.row i).Grown (a.grain.retake (p i) (a.width i))
  has {a b} e := (c.row i).Legal (e.shoot.retake (p i) (a.width i) (b.width i))
  obj _ h := ⟨_, h⟩
  map _ h _ _ := ⟨_, h⟩

/-- Partial seed map to one row. -/
def lift [AddCommGroup D] (eff : D → Prop) (i : I) :
    (c.grove.seeds eff).Dap ((c.row i).grove.seeds eff) where
  ok v := (c.clip i).ok v.1
  has
    | .horizontal e _ => (c.clip i).has e
    | .vertical _ _ => True
  obj v h := ((c.clip i).obj v.1 h, v.2)
  map
    | .horizontal e d, h, a, b => .horizontal ((c.clip i).map e h a b) d
    | .vertical _ e, _, _, _ => .vertical _ e

variable {c}

theorem Valid.clip (h : c.Valid) : Graph.Dap.Total U.f c.clip where
  ok a := a.eligible
  has e := (h.legal e.legal).mono fun _ t => t _ _

theorem Valid.total (h : c.Valid) [AddCommGroup D] (eff : D → Prop) :
    Graph.Dap.Total U.f (c.lift eff) where
  ok v := h.clip.ok v.1
  has
    | .horizontal e _ => h.clip.has e
    | .vertical _ _ => .of_forall fun _ => trivial

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Clippings

namespace OAI.NumberTheory.Langlands.LatticeModifications

open DG _root_.CategoryTheory Lab

variable {I ι : Type} {U : UFrame I} {L : Lab ι}

namespace Lab.Catalog

variable (B : Catalog U L) (V : Venue L) {G : Graph}

/-- Arrow to a Book emulating prescribed behavior on a sparse graph. -/
structure Echoes (x : G.Rep V.C.Obj) (y : ∀ i, G.Rep (B.C i).Obj)
    (F : V.C ⟶ B.book.C) : Prop extends V.Passport B.book (.id _) 1 F where
  issues : B.bup.Issues y (x.post F.h)

/-- Choose an echoing arrow whenever one exists. -/
def echo (x : G.Rep V.C.Obj) (y : ∀ i, G.Rep (B.C i).Obj) : V.C ⟶ B.book.C :=
  letI : Nonempty (V.C ⟶ B.book.C) :=
    (Stable.zero (C := V.C.bar ⤇ B.book.C)).nonempty.map DMap.mk
  Classical.epsilon (B.Echoes V x y)

end Lab.Catalog

namespace PIT.Clippings

variable {J D : Type} {M : Machine J} {S : I → Type} {p : ∀ i, S i → J}
  [AddCommGroup D] {eff : D → Prop}
  (c : Clippings U M p)
  (V : Venue L) (B : Catalog U L)
  (x : (c.flat.grove.seeds eff).Rep V.C.Obj)
  (y : ∀ i, ((c.row i).grove.seeds eff).Rep (B.C i).Obj)

/-- Specification of the sample arrow: scale 1, and sends clipped
seeds to the coordinate generators. -/
abbrev Emulates :=
  B.Echoes V (x.pre (c.forget eff)) (fun i => (c.lift eff i).fill (y i))

abbrev emulate :=
  B.echo V (x.pre (c.forget eff)) (fun i => (c.lift eff i).fill (y i))

end PIT.Clippings
end OAI.NumberTheory.Langlands.LatticeModifications
