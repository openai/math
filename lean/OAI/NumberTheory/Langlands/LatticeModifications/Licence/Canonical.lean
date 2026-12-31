module

public import OAI.NumberTheory.Langlands.LatticeModifications.Correct
public import OAI.NumberTheory.Langlands.DG.Discrete

/-! # Licence: the canonical priced category of sections -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.Licence

open _root_.CategoryTheory DG

/-!
A public checkpoint for station authentication. Inputs:
* `d`: pencil dimensions, one per color.
* `S : Test`: tester presentation via raw packets.
* `G : Graph`: seed quiver.
* `M : Metal`: coefficient category with price.
* `R : Roll`: raw readings: for each seed generate at positive labels
  (live packets), including packet-arrow maps and seed-edge maps.

`Canonical d S G M R m C p g` says: C with price family p and
seed diagram g is an authentic category of sections for these data.
`m` is the sealing mode (e.g. direct).
-/

variable {ι : Type} [Fintype ι] (d : ι → ℕ) (S : Test ι)

/-- Projective pencil available using packets. -/
def Axis :=
  ∃ s : Lab.Stencil ι ι, (∀ x, s.label x = x) ∧ (∀ z, s.route z = z) ∧
    Nonempty (S.Pencil d s)

/-- Pick one line for each label by rank criterion. -/
def Lines (l : (ι → ℚ) → S.Packet) : Prop :=
  ∀ x, S.rank (l x) = 1 ∧ S.label (l x) = x

variable (G : Graph) (M : Metal)
variable (R : Roll G S.Packet M.C.Obj)
variable (m : Seal.Mode)

/-- Line evaluations from tester representations. -/
abbrev evalLines (l : (ι → ℚ) → S.Packet) (x) :=
  (S.atPacket M.C (l x)).h

/-- Tester pricing charter, full separated cone. -/
structure Charter (Q : (ι → ℂ) → Price (S.Rep M.C).triCat) : Prop where
  cone : S.cone = Lab.orthant ι
  coeff : M.Good
  tester : S.Good
  axis : Axis d S
  lines : ∃ l, Lines S l
  model {l} : Lines S l → Probe.Model d (evalLines S M l) M.price Q
  unique {l V} : Lines S l → Probe.View d (evalLines S M l) M.price V →
    Set.EqOn Q V Probe.upper

/-- Seed diagram on the tester reads R on live packets. -/
abbrev Reads (g : G.Rep (S.Rep M.C).Obj) :=
  Nonempty (R.Frame (g.post (S.observe M.C)))

/-- Seal these tester readings using all price parameters jointly. -/
@[implicit_reducible]
def base (Q : (ι → ℂ) → Price (S.Rep M.C).triCat) (g : G.Rep (S.Rep M.C).Obj) :
    SealBase where
  T := S.Rep M.C
  K := G.shape
  eval := g.diag
  I := (Probe.upper : Set (ι → ℂ))
  price z := Q z.1


open Filter in
/-- Between seed generators the Hom has no negative cohomology
and equality is detected on arbitrarily positive packets. -/
def Clear {Q a} (s : Seal (base S G M Q a)) : Prop :=
  ∀ i j, s.S.NoNeg (s.gen.ob i) (s.gen.ob j) ∧
    ∀ f g : s.gen.ob i ⟶ s.gen.ob j,
      (∀ᶠ x in S.high,
        (S.atPacket M.C x).h.map (s.test.h.map f) = (S.atPacket M.C x).h.map (s.test.h.map g)) →
      f = g

/-- Canonical priced category of sections.
Equivalence to a genuine seal over the tester, price- and graph-preserving.
Prices outside `Probe.upper` (positive imaginary parts) are irrelevant.
Authority for direct sealing: take `m` direct. -/
def Canonical (C : DGCat.{0}) [Stable C] (p : (ι → ℂ) → Price C.triCat)
    (g : G.Rep C.Obj) : Prop :=
  (∀ i, S.Tail (R.live i)) ∧
  ∃ Q, Charter d S M Q ∧
    ∃ a, Reads S G M R a ∧
      (∀ b, Reads S G M R b → Nonempty (a ≅ b)) ∧
      ∃ s : Seal (base S G M Q a), s.Spec m ∧ Clear S G M s ∧
        ∃ e : C ≅ s.S,
          (∀ z, (p z.val).Display (s.price z) e.hom.h) ∧
          Nonempty (g.post e.hom.h ≅ s.gen.sketch)

end OAI.NumberTheory.Langlands.LatticeModifications.Licence
