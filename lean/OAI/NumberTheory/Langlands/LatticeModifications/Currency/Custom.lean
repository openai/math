module

public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Pose
public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Spread
import OAI.NumberTheory.Langlands.LatticeModifications.AssemblyBasic

/-!
# Custom comparisons: viewer/kernel criterion for moving payments

To compare along a user's comparisons instead of ours, we
can start at suitable grids already on the larger system, and move the
measurement back. This file develops a criterion for such comparisons in
terms of the viewer and kernel compatibility of the wires at those grids.

First we recall a uniqueness principle: comparing the kernels suffices to
compare masses, thanks to assembly (the mass can be recovered from kernels
of subdivisions; here we go through an isomorphism).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency

open Pair
open scoped Ac
set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

variable {M : Type}

section Mass
variable {E : Ac.{0}} [Abel E] [Measured E]

private theorem recovered [LengthComplete E] [GeneralizedBooleanAlgebra M]
    {Ω : M} {X Y U V : E}
    {K : M → Sb X} {L : M → Sb Y} {μ ν : M → ℝ} {p : M → Mor X U} {q : M → Mor Y V}
    (a : Assembly Ω K μ p) (b : Assembly Ω L ν q)
    (i : IsoA X Y) (h : ∀ w, i.hom.push (K w) = L w) : μ Ω = ν Ω := by
  have f := a.extend (b.toContrib.pre i.hom fun w => (h w).le)
  have g := b.extend (a.toContrib.pre i.inv fun w => by
    rw [← h w, ← Mor.seq_push, i.hom_inv, Mor.aid_push])
  rw [← a.attains, ← b.attains]
  refine (len E).iso ⟨Mor.extendFamily p (fun w => i.hom ≫ₐ q w),
    Mor.extendFamily q (fun w => i.inv ≫ₐ p w), ?_, ?_⟩
  · exact a.ext fun w => by
      rw [← Mor.seq_assoc, f, Mor.seq_assoc, g, i.hom_inv_seq, Mor.seq_aid]
  · exact b.ext fun w => by
      rw [← Mor.seq_assoc, g, Mor.seq_assoc, f, i.inv_hom_seq, Mor.seq_aid]

end Mass

universe u

variable {S E : Ac.{0}} [Tensor S] [Abel S] [Measured S] [Abel E] [Measured E]
    {F : AF S E} {A : Active F} {T : Store.{0}} {d : Stored T A} {r : T.Region}
    {v v' w w' : Venue.{u} d r}

theorem mass_compares [GeneralizedBooleanAlgebra M] {bank}
    {c : Deal v.hall v'.hall M} {b : Deal w.hall w'.hall M}
    (hc : c.Good bank) (hb : b.Good bank)
    {i i' j j'} {δ : IsoA (F (w.hall.wire j)) (F (v.hall.wire i))}
    {δ' : IsoA (F (w'.hall.wire j')) (F (v'.hall.wire i'))}
    (h : ∀ ω, Swivel d δ δ' (F.sub (b.ker j j' ω)) (F.sub (c.ker i i' ω))) :
    b.mass j j' = c.mass i i' := by
  have : LengthComplete E := hc.left_complete
  funext Ω
  obtain ⟨_, p⟩ := hb.lifts j' Ω
  obtain ⟨_, q⟩ := hc.lifts i' Ω
  exact recovered (E := E) (p.assembly j) (q.assembly i) (A.mapIso δ δ') fun ω => (h ω).transport

namespace Pose

variable {R : Ac.{0}} [Tensor R] [Abel R] [Measured R]
    {t : Tax R S}
    (x : Pose t w) (y : Pose t w')

set_option backward.isDefEq.respectTransparency.types false in
/-- Viewer matches for the labels of this pose, along a specified comparison. -/
structure Match (v : Venue.{u} d r) (g : AF v.cat.ac w.cat.ac) where
  pick : x.shape.Label → v.ix
  gauge (i) : IsoA (F (w.hall.wire (x.idx i))) (F (v.hall.wire (pick i)))
  seed : AI (v.hall.w.seq g) w.hall.w
  read (i) : AI (v.hall.view (pick i)) (g.seq (w.hall.view (x.idx i)))
  spectate (i a) :
    A.wr (gauge i).hom a ≫ₐ ((v.hall.atom (pick i)).run a).hom ≫ₐ ((read i).app _).hom ≫ₐ
      (w.hall.view (x.idx i)).map (seed.app a).hom = ((w.hall.atom (x.idx i)).run a).hom

variable {g : AF v.cat.ac w.cat.ac} {h : AF v'.cat.ac w'.cat.ac}

variable {x y} in
/-- Kernel compatibility on the matched wires. -/
def Match.Aligns (p : x.Match v g) (q : y.Match v' h)
    (c : Deal v.hall v'.hall M) (b : Deal w.hall w'.hall M) : Prop :=
  ∀ i j ω, Swivel d (p.gauge i) (q.gauge j)
    (F.sub (b.ker (x.idx i) (y.idx j) ω))
    (F.sub (c.ker (p.pick i) (q.pick j) ω))

/-- Keep just the labels of this pose. -/
abbrev trim : Venue.{u} d r where
  cat := w.cat
  peel := w.peel
  ix := ULift.{u} x.shape.Label
  stage := {
    cast := w.stage.cast
    view i := w.stage.view (x.idx i.down)
    wire i := w.stage.wire (x.idx i.down)
    read i := w.stage.read (x.idx i.down)
  }
  cap := w.cap

/-- Same wires and measurement grids. Station agrees by definition. -/
abbrev onTrim : Pose t x.trim where
  shape := x.shape
  slot i := ⟨⟨i⟩, x.wire i, x.twist i⟩
  price := x.price
  edge := x.edge
  move := x.move

abbrev trimDeal (b : Deal w.hall w'.hall M) : Deal x.trim.hall y.trim.hall M where
  ker i j := b.ker (x.idx i.down) (y.idx j.down)
  mass i j := b.mass (x.idx i.down) (y.idx j.down)

variable {x y} {b : Deal w.hall w'.hall M}

theorem Good.onTrim (a : x.Good) : x.onTrim.Good :=
  ⟨a.projects, a.edge⟩

theorem Paired.onTrim {k} (a : x.Paired y k b) : x.onTrim.Paired y.onTrim k (x.trimDeal y b) :=
  ⟨a.test, a.mass⟩

def Match.spread (p : x.Match v g) : Spread v x.trim g where
  pick i := p.pick i.down
  gauge i := p.gauge i.down
  seed := p.seed
  read i := p.read i.down
  spectate i := p.spectate i.down

theorem Match.Aligns.paired [GeneralizedBooleanAlgebra M] {bank}
    {p : x.Match v g} {q : y.Match v' h} {c : Deal v.hall v'.hall M}
    (a : p.Aligns q c b) (hc : c.Good bank) (hb : b.Good bank) :
    p.spread.Paired q.spread c (x.trimDeal y b) where
  test i j := a i.down j.down
  mass i j := mass_compares hc hb (a i.down j.down)

end Pose

end OAI.NumberTheory.Langlands.LatticeModifications.Currency
