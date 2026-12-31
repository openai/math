module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Anchor
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Beamlet

/-! # Uniform unary kit conclusions -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false


open DG
variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
variable {f : Starlight} {F : Face} {m : f.records I}
variable {O : Objective (f.years I) U F m}
variable (g : Focus O)

abbrev Focus.euler (p : O.Token) (X : O.C) : ℝ :=
  ∑ᶠ j : ℤ, (-1 : ℝ) ^ j * len (f.E U) (obs (g.Γ p) X j)

/-- Frame reads raw permitted maps, not just their representatives. -/
def Focus.Films : Prop :=
  ∀ x {p q : O.Token} {d} (_ : O.edict.program.Go false p.val q.val d)
      (hp : O.fol.roll.live x p) (hq : O.fol.roll.live x q),
    (g.gauge.beam (O.edict.program.arrow p q d)).app _ ≫ₐ g.frame x q hq =
      g.frame x p hp ≫ₐ g.l.read hp hq (d.wl _)

/-- A perspective is independent of eye selection and spectator installation.
We include the band assertion for **every** Lens. -/
structure Perspective : Prop where
  sharp : g.Sharp
  films : g.Films
  lens : Nonempty (Lens g)
  peer {p q} (label : O.label p = O.label q) (rank : O.wt p = O.wt q) :
    Nonempty (AI (g.Γ p) (g.Γ q))
  finite (p) (X) : Set.Finite { j | ¬ IsZeroA (obs (g.Γ p) X j) }
  charge {a : O.Scope} (i : a.Eye) (X : O.C) :
    MvPolynomial.eval (Lab.rc (Lab.qr (O.label i.p))) (O.venue.P.χ X) = (g.euler i.p X : ℂ)
  wide {a : O.Scope} {w c} : a.Allows w c → ∃ i : a.Eye, i.w = w ∧ i.fee = c
  prints {a : O.Scope} {d pad} {p : Plate d pad} (t : Beamlet O d)
    (r : Lens g) (h : t.SafeOn a p) : (t.band r h).Matches
  fits {a : O.Scope} {d pad} {p : Plate d pad} (t : Beamlet O d)
    (r : Lens g) (h : t.SafeOn a p) {P} : t.Eligible p P → (t.band r h).Fits p.budget P
  rooms {a : O.Scope} (v : a.Open) (r : Lens g) :
    ∃ d, ∃ p : Plate d 0, (r.album a).Rooms p.panel p.budget



namespace Perspective

variable {g} (s : Perspective g)
include s

theorem eye {a : O.Scope} (v : a.Open) : Nonempty a.Eye :=
  let ⟨_,_,hw⟩ := v.some
  let ⟨i,_⟩ := s.wide hw
  ⟨i⟩

/-- In particular each open scope has some band fit somewhere.
This statement doesn't require admission at every price! -/
theorem admits {a : O.Scope} (v : a.Open) (r : Lens g) :
    ∃ d, ∃ p : Plate d 0, ∃ k : (r.album a).Band p.panel, ∃ P, k.Fits p.budget P := by
  obtain ⟨i⟩ := s.eye v
  obtain ⟨d,p,g⟩ := s.rooms v r
  obtain ⟨P,h⟩ := g {i}
  obtain ⟨k,b,_⟩ := h i (Finset.mem_singleton_self i)
  exact ⟨d,p,k,P,b⟩

end Perspective

namespace Camera
variable {g} {e : Spool f U} (k : Camera e g)

def Level : Prop :=
  ∀ x p, O.fol.roll.live x p → ∀ X,
    Above (g.Γ p) 0 (O.C.unpack (k.showpiece.action (O.gen.obj x) X)) ∧
    Below (g.Γ p) 0 (O.C.unpack (k.showpiece.action (O.gen.obj x) X))

@[instance_reducible]
def mount (s : Perspective g) (h : k.Level) : Mount e g where
  toCamera := k
  conducts r a v :=
    let ⟨_,_,_,_,b⟩ := s.admits v r
    ⟨fun i => h _ _ i.live,k.static r,b.detects (k.roles r a) (fun i => h O.root i.p i.live)⟩

end Camera

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
