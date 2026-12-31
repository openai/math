module

public import OAI.NumberTheory.Langlands.ShapeBatch
public import OAI.NumberTheory.Langlands.TensorCoherence

/-!
# Scene shapes

A **machine** consists of anchors and pins. A pin is instantiated from a
stamp referencing certain anchors. Pins are a tensor *context*; in particular
instances may be repeated.

Both anchors and copies of a stamp need to be treated as distinct vertices
in the tape realizations. Machine embeddings guarantee this convention.
They use anchor embeddings at source shapes of each stamp.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac


/-- The two canonical embeddings into a pair shape. -/
abbrev fstA (A B : Shape) : A.pos ↪ (A.pair B).pos := ⟨Sum.inl, Sum.inl_injective⟩

abbrev sndA (A B : Shape) : B.pos ↪ (A.pair B).pos := ⟨Sum.inr, Sum.inr_injective⟩

structure Palette (N : Ac.{0}) where
  root : N
  Stamp : Type
  src : Stamp → Shape
  pay : Stamp → N

structure Plug {N : Ac.{0}} (P : Palette N) (A : Shape) where
  stamp : P.Stamp
  hook : (P.src stamp).pos ↪ A.pos

/-- Cables: a context of pins, referencing shared anchors. -/
abbrev Loom {N : Ac.{0}} (P : Palette N) (A : Shape) := Ctx (Plug P A)

variable {N : Ac.{0}} {P : Palette N}
variable {A B : Shape}

abbrev Plug.cash (x : Plug P A) := P.pay x.stamp

abbrev Plug.plug (f : A.pos ↪ B.pos) (x : Plug P A) : Plug P B :=
  ⟨x.stamp, x.hook.trans f⟩

abbrev shiftL (f : A.pos ↪ B.pos) (c : Loom P A) : Loom P B :=
  c.relabel (Plug.plug f)

abbrev cash [Tensor N] (c : Loom P A) : N := c.eval Plug.cash

structure Machine (P : Palette N) where
  A : Shape
  pins : Loom P A

abbrev Palette.tray [Tensor N] (P : Palette N) (A : Shape) : N :=
  A.pow P.root

def Palette.trayIso [Tensor N] (P : Palette N) (e : A.pos ≃ B.pos) :
    IsoA (P.tray A) (P.tray B) :=
  Ctx.Iso.coh
    (X := ⟨A, fun _ => ()⟩) (Y := ⟨B, fun _ => ()⟩)
    ⟨e, fun _ => rfl⟩ (fun _ => P.root)

namespace Machine

abbrev amb [Tensor N] (m : Machine P) : N :=
  P.tray m.A ⊗ₒ cash m.pins

abbrev empty (P : Palette N) (A : Shape) : Machine P := ⟨A, .one⟩

/-- Add more pins. -/
abbrev take (m : Machine P) (c : Loom P m.A) : Machine P := ⟨m.A, .pair m.pins c⟩

/-- Add more anchors. -/
abbrev grow (m : Machine P) (f : m.A.pos ↪ A.pos) : Machine P :=
  ⟨A, shiftL f m.pins⟩

/-- Side-by-side mounting. -/
abbrev pair (m n : Machine P) : Machine P :=
  ⟨m.A.pair n.A, .pair (shiftL (fstA ..) m.pins) (shiftL (sndA ..) n.pins)⟩

/-- The natural associators. -/
def onTake [Tensor N] (m : Machine P) (c : Loom P m.A) :
    IsoA (m.amb ⊗ₒ cash c) (m.take c).amb :=
  tAssoc ..

def onPair [Tensor N] (m n : Machine P) :
    IsoA (m.amb ⊗ₒ n.amb) (m.pair n).amb :=
  tInterchange ..

structure Emb (m n : Machine P) where
  a : m.A.pos ↪ n.A.pos
  p : (shiftL a m.pins).Emb n.pins

structure Iso (m n : Machine P) where
  a : m.A.pos ≃ n.A.pos
  p : (shiftL a.toEmbedding m.pins).Iso n.pins

variable {m n l : Machine P}

def Iso.emb (e : Iso m n) : Emb m n := ⟨e.a.toEmbedding, e.p.emb⟩

def Iso.coh [Tensor N] (e : Iso m n) : IsoA m.amb n.amb :=
  (P.trayIso e.a).tensor (e.p.coh Plug.cash)

theorem Emb.ext {e f : Emb m n} (ha : ∀ i, e.a i = f.a i) (hp : ∀ i, e.p i = f.p i) : e = f := by
  cases e; cases f
  cases Function.Embedding.ext (fun i => ha i)
  cases Ctx.Emb.ext hp
  rfl

theorem Iso.ext {e f : Iso m n} (ha : ∀ i, e.a i = f.a i) (hp : ∀ i, e.p i = f.p i) : e = f := by
  cases e; cases f
  cases Equiv.ext ha
  cases Ctx.Iso.ext hp
  rfl

def Iso.refl (m : Machine P) : Iso m m := ⟨Equiv.refl _, .refl _⟩

def Emb.refl (m : Machine P) : Emb m m := (Iso.refl m).emb

def Emb.trans (e : Emb m n) (f : Emb n l) : Emb m l :=
  ⟨e.a.trans f.a, (e.p.relabel (Plug.plug f.a)).trans f.p⟩

def Iso.trans (e : Iso m n) (f : Iso n l) : Iso m l :=
  ⟨e.a.trans f.a, (e.p.relabel (Plug.plug f.a.toEmbedding)).trans f.p⟩

def Iso.symm (e : Iso m n) : Iso n m where
  a := e.a.symm
  p := ⟨e.p.equiv.symm, fun i => by
    change _ = Plug.plug _ (n.pins.lab i)
    rw [← e.p.symm.lab i]
    let j := e.p.equiv.symm i
    change _ = Plug.plug (e.a.toEmbedding.trans e.a.symm.toEmbedding) (m.pins.lab j)
    rw [show e.a.toEmbedding.trans e.a.symm.toEmbedding = .refl _ from
      Function.Embedding.ext (fun k => e.a.symm_apply_apply k)]
    rfl⟩

def Emb.take (m : Machine P) (c : Loom P m.A) : Emb m (m.take c) :=
  ⟨.refl _, .inl ..⟩

def Emb.left (m n : Machine P) : Emb m (m.pair n) :=
  ⟨fstA .., .inl ..⟩

def Emb.right (m n : Machine P) : Emb n (m.pair n) :=
  ⟨sndA .., .inr ..⟩

end Machine
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
