module

public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Spool.Recover

/-! # All fixed bare seeds are among the clips -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Hedge

open _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab DG _root_.CategoryTheory _root_.Filter

variable {I J : Type} {M : Machine I} {V : UFrame J}
    {h : Hedge M} {w : Hedge (M.retake (fun i : Σ _ : J, I => i.2))}

/-- Clipping with literal row hedge. -/
abbrev spool (h : Hedge M) (V : UFrame J)
    (w : Hedge (M.retake (fun i : Σ _ : J, I => i.2))) :
    Clippings V (M.retake (fun i : Σ _ : J, I => i.2)) (fun j i => ⟨j,i⟩) :=
  ⟨w,fun _ => h⟩

namespace Reprise

variable (r : h.Reprise _ w)
    {D : Type} [AddCommGroup D] (eff : D → Prop)
    (V)

def ring : h.grove.graph.Map (h.spool V w).grove.graph where
  obj v := ⟨_, r.grown v.property, fun _ => v.val.width,
    .of_forall fun _ => v.property⟩
  map e := ⟨_, r.legal e.legal _ _⟩

abbrev loopSeeds :=
  (r.ring V).box (.id (PIT.relief eff))

abbrev draw :=
  (r.loopSeeds V eff).comp ((h.spool V w).forget eff)

lemma loop_iso (j : J) {A : Type} [Category A]
    [Limits.HasZeroObject A] [Limits.HasZeroMorphisms A]
    (y : (h.grove.seeds eff).Rep A) :
    Nonempty (((((h.spool V w).lift eff j).fill y).pre (r.loopSeeds V eff)) ≅ y) := by
  let d := (h.spool V w).lift eff j
  have e (v : (h.grove.seeds eff).Obj) : d.ok ((r.loopSeeds V eff).obj v) :=
    v.1.property
  refine ⟨Graph.Rep.isoMk (fun v => d.iso y _ (e v)) ?_⟩
  intro v w f
  cases f with
  | horizontal x a =>
    exact d.nat y ((r.loopSeeds V eff).map (.horizontal x a)) x.legal (e _) (e _)
  | vertical x a =>
    exact d.nat y ((r.loopSeeds V eff).map (.vertical x a)) trivial (e _) (e _)

variable {V eff}

/-- Literal issue on the original quiver. -/
theorem printLoop {σ : Type} {L : Lab σ} (B : Catalog V L)
    {X : DGCat.{0}} {x : (w.grove.seeds eff).Rep X.Obj}
    {y : ∀ j, (h.grove.seeds eff).Rep (B.C j).Obj} {f}
    (s : (h.spool V w).Samples B x y f) :
    B.bup.Issues y ((x.pre (r.draw V eff)).post f.h) :=
  ((show Catalog.Samples .. from s).issues.pre (r.loopSeeds V eff)).iso
    (fun j => r.loop_iso V eff j _) ⟨.refl _⟩

end Reprise
end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Hedge

namespace OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Spool

open Supply _root_.Filter Lander Emission PIT DG _root_.CategoryTheory
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {border : Legend.Patch l}
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D} {b : Album x U}

variable [Serre.Available.{0}] (r : Spool x U V) (g : Face) (a : b.Snap)

abbrev stock (g : Face) (a : b.Snap) := (b.run.years.lot U g a.m).hedge

lemma loop :
    (stock g a).Reprise (fun i : Σ _ : J, I => i.2) (r.clipper g a).flat :=
  ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,(V.rightPlayback U).r.tendsto⟩

abbrev draw :=
  (r.loop g a).draw V g.plainHead.eff

abbrev seeds (g : Face) (a : b.Snap) := (stock g a).grove.seeds g.plainHead.eff

open _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab

/-- Restrict any clip-wise sampling result to a **literal**
issuing result on the entire fixed bare seed quiver.
Applies to both bare and revenue conclusions of recovery. -/
theorem printLoop (c : Seal.Mode)
    {σ : Type} {L : Lab σ} (B : Catalog V L)
    {f : ((r.hall g a).sec c).C ⟶ B.book.C}
    {y : ∀ j, (seeds g a).Rep (B.C j).Obj}
    (s : (r.clipper g a).Samples (eff := g.plainHead.eff) B
      ((r.hall g a).gen c) y f) :
    B.bup.Issues y ((((r.hall g a).gen c).pre (r.draw g a)).post f.h) :=
  (r.loop g a).printLoop B s

end OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Spool
