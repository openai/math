module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Reflex

/-! # A loop and its repeated lenses -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

open DG _root_.CategoryTheory Probe
variable {I : Type} [Serre.Available.{0}] {f : Starlight} {U : UFrame I}

structure Relay (f : Starlight) (U : UFrame I) where
  p : f.y.Buttons
  s : ℕ → ℕ
  A : f.S.Request
  F : Face
  G : Face
  i : (f.S.theme I).Pad U
  ring : Loop.Ringing U f.y p s A F G
  fits : Loop.Fits A F G i
  c : Seal.Mode

namespace Relay
variable (r : Relay f U)

abbrev slow : Reflex f U (Loop.two U) :=
  ⟨_,_,_,r.c,_,_,r.ring.again r.fits⟩

abbrev fast : Reflex f U (Loop.two U) :=
  ⟨Loop.fast U,r.F,r.i.data,r.c,Loop.buttons r.p I,r.s,
    ⟨r.ring.once.grown r.fits,r.ring.twice.grown (r.ring.fast_fits r.fits)⟩⟩

abbrev home := r.slow.left
abbrev left := r.slow.right
abbrev right := r.fast.right
abbrev depot := bareDepot f.K r.c
abbrev year (_ : Relay f U) := f.years (Sigma fun _ : I => I)
abbrev π (U : UFrame I) := UFrame.Reindex.id (Loop.two U)

abbrev walk : r.left.venue.C ⟶ r.right.venue.C :=
  r.depot.walk r.year (Loop.patch r.A _) r.F r.G (Loop.left r.i) (Loop.right r.i)
abbrev cat := Lab.Catalog.family U (fun _ => r.home.venue)
abbrev exit : r.right.venue.C ⟶ r.cat.book.C :=
  r.depot.scan r.year (π U) r.F r.fast.n


abbrev clips := r.year.clips (π U) r.F r.fast.n
abbrev forget := r.clips.forget r.F.plainHead.eff
abbrev lifted := r.clips.lift r.F.plainHead.eff

omit [Serre.Available] in
theorem choir : r.year.Choir (π U) (Loop.buttons r.p _) r.s r.F r.fast.n :=
  ⟨r.ring.ci,Function.bijective_id,r.fast.again.tgt,.of_forall fun _ => r.fast.again.src⟩

lemma emulates [BareLaw] : r.cat.Echoes r.right.venue (r.right.gen.pre r.forget)
    (fun i => (r.lifted i).fill r.home.gen) r.exit := by
  have h := (BareLaw.valid _ r.c).sampled r.choir
  exact h

variable [Db.Law]

abbrev H := r.slow.A
abbrev L := r.slow.B
abbrev R := r.fast.B

abbrev fold (_ : Relay f U) :=
  U.rankedFlat (fun _ => U) (fun _ _ => f.W.C)


end Relay

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
