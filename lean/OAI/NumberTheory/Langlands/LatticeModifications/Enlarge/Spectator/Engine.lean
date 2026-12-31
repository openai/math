module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Spectator.Formula
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Periscope
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Pocket
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Periscope.Static

/-!
# Extending spectator compatibility along a change of coefficients

We begin with specified naked and spectator readings on the old side,
packaged in `Measurement`. With generation, pocket compatibility,
static lifts and detection, we can identify the spectator sources on
the new side as acted objects and recover the readings in terms of
the new actor (`compare`). See `Formula` for context.

The crucial use of the old active pocket is to pass from the unit to
any spectator by generation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Spectator

open scoped Ac
open Pair ActionA

/- Basic argument with a generator.
Suppose we have identified the two functors after postcomposition
by Γ₁, also after postcomposition by Γ₂, etc. If the chosen
identifications lift at the generator to one comparison, and if
the family jointly detects endomorphisms there, then we can lift
the whole lot simultaneously. -/
private theorem extend
    {P D E : Ac.{0}} {G : P} {U V : AF P D} {I : Type*}
    (gen : Generates G) (base : IsoA (U G) (V G))
    (Γ : I → AF D E)
    (detect : ∀ {f g : Mor (V G) (V G)}, (∀ i, (Γ i).map f = (Γ i).map g) → f = g)
    (read : ∀ i, AI (U.seq (Γ i)) (V.seq (Γ i)))
    (h : ∀ i, (Γ i).map base.hom = ((read i).app G).hom) :
    ∃ e : AI U V, e.app G = base ∧
      ∀ i b, (Γ i).map (e.app b).hom = ((read i).app b).hom := by
  have nat (p : Mor G G) : U.map p ≫ₐ base.hom = base.hom ≫ₐ V.map p := by
    apply base.inv_isIso.cancel_left.mp
    apply detect
    intro i
    rw [AF.map_seq, AF.map_seq, AF.map_seq, AF.map_seq, h]
    exact congrArg (_ ≫ₐ ·) ((read i).natural p)
  obtain ⟨e, he⟩ := gen.extendIso base nat
  refine ⟨e, he, fun i b => ?_⟩
  have r : e.hom.post (Γ i) = (read i).hom := gen.extAT (by
    rw [AT.post_app, AI.hom_app, he]
    exact h i)
  exact congrArg (·.app b) r

variable {S D D' E E' : Ac.{0}} [Tensor S] {T T' : Store.{0}}
  {F : AF S E} {A : Active F} {d : Stored T A} {k : T.Region}

/-- Old spectator readings at a wire. They are given
on an extension `cast` of the old spectator source functor to the pocket.
We also have a new observation and comparison `R`.

The aim is compatibility with this comparison; `compare` achieves
this simultaneously over a family of measurements.
-/
structure Measurement (cast : AF (Pocket d k) D) (W : D)
    (j : AF D D') (ℓ : AF E E') (x : ActionA D' S) (y : ActionA E' S) where
  Γ : AF D E
  wire : S
  naked : IsoA (F wire) (Γ W)
  read : AI (Pocket.left d k wire) (cast.seq Γ)
  Γ' : AF D' E'
  R : AI (Γ.seq ℓ) (j.seq Γ')
  m : x.ModData y Γ'

variable {cast : AF (Pocket d k) D} {W : D}
  {j : AF D D'} {ℓ : AF E E'} {x : ActionA D' S} {y : ActionA E' S}

namespace Measurement

variable (t : Measurement cast W j ℓ x y)

/-- Old spectator reading. -/
abbrev run (b : S) : IsoA (F (t.wire ⊗ₒ b)) (t.Γ (cast (Pocket.passive d k b))) :=
  t.read.app (Pocket.passive d k b)

/-- The old reading at unit extends the naked reading. -/
def Valid (chair : IsoA (cast (Pocket.unit d k)) W) : Prop :=
  (t.run (tUnit S)).hom ≫ₐ t.Γ.map chair.hom =
    F.map (tRUnit t.wire).hom ≫ₐ t.naked.hom

/-- The naked reading after enlargement, with the new actor data. -/
abbrev peek (v : Variant F ℓ) : Periscope v.af x y (j W) :=
  ⟨t.Γ', t.wire, via t.R t.naked, t.m⟩

end Measurement

variable {v : Variant F ℓ} {A' : Active v.af}

/-- Compatibility needed of the change of coefficients. -/
structure Transfers (d : Stored T A) (k : T.Region)
    (d' : Stored T' A') (k' : T'.Region) : Prop where
  pocket {b c} (f : Mor (F b) (F c)) : d.Supports k f → d'.Supports k' (ℓ.map f)
  wl {b c} (X : S) (f : Mor (F b) (F c)) :
    ℓ.map (A.wl X f) = A'.wl X (ℓ.map f)

variable {d' : Stored T' A'} {k' : T'.Region} (tr : Transfers d k d' k')

namespace Transfers

private def send (tr : Transfers d k d' k') : AF (Pocket d k) (Pocket d' k') where
  obj b := b
  map f := ⟨_, tr.pocket f.1 f.2⟩
  map_aid _ := Subtype.ext (ℓ.map_aid _)
  map_seq _ _ := Subtype.ext (ℓ.map_seq ..)
  map_add _ _ := Subtype.ext (ℓ.map_add ..)

private lemma passive {b c : S} (f : Mor b c) :
    tr.send.map ((Pocket.passive d k).map f) = (Pocket.passive d' k').map f :=
  Subtype.ext (v.eqn f).symm

end Transfers

namespace Measurement

variable (t : Measurement cast W j ℓ x y)

/-- After change of coefficients, the old readings are natural for
pocket arrows acting via `send`. -/
private def patch : AI (tr.send.seq (Pocket.left d' k' t.wire))
    ((cast.seq j).seq t.Γ') where
  app b := via t.R (t.run b)
  natural {b c} f := by
    change A'.wl t.wire (ℓ.map f.1) ≫ₐ _ = _
    erw [← tr.wl]
    exact ((t.read.post ℓ).trans (t.R.pre cast)).natural f

variable (chair : IsoA (cast (Pocket.unit d k)) W)
  (z : (regular S).ModData y v.af)

/-- At unit, the patch reading already agrees with that of the new action. -/
private lemma at_unit (valid : t.Valid chair) :
    (via t.R (t.run (tUnit S))).hom ≫ₐ
      t.Γ'.map (j.map chair.hom ≫ₐ (x.unit (j W)).inv) =
    ((t.peek v).go z (tUnit S)).hom := by
  apply (t.Γ'.iso (x.unit (j W))).hom_isIso.cancel_right.mp
  rw [AF.iso_hom, (t.peek v).go_unit, Mor.seq_assoc, ← AF.map_seq,
    Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid]
  change (ℓ.map _ ≫ₐ _) ≫ₐ (j.seq t.Γ').map chair.hom =
    v.af.map _ ≫ₐ ℓ.map _ ≫ₐ _
  rw [v.af_map, Mor.seq_assoc, ← t.R.natural, AF.seq_map,
    ← raₐ% ℓ.map_seq, valid, raₐ% ℓ.map_seq]

end Measurement

variable {I : Type*}

include tr in
/-- Compare spectator sources after enlargement. Assumptions:

* generation in the old pocket, and transfer of pocket arrows;
* old readings compatible at the naked seed;
* new static lifts measured on the corresponding new observations;
* detection by the family of new observations.

Returns a *single* identification working simultaneously for every
measurement. -/
theorem compare
    (gen : Generates (Pocket.unit d k))
    (chair : IsoA (cast (Pocket.unit d k)) W)
    (t : I → Measurement cast W j ℓ x y)
    (valid : ∀ i, (t i).Valid chair)
    (z : (regular S).ModData y v.af)
    (lift : Periscope.Static (fun i => (t i).peek v) z d' k')
    (det : Periscope.Detects (fun i => (t i).peek v)) :
    ∃ β : AI (((Pocket.passive d k).seq cast).seq j) (x.left (j W)),
      β.app (tUnit S) = (j.iso chair).trans (x.unit (j W)).symm ∧
      ∀ i, Represents β (t i).m z (via (t i).R (t i).naked)
        (fun b => via (t i).R ((t i).run b)) := by
  -- Compare on the whole old pocket.
  let U := cast.seq j
  let V := tr.send.seq (Periscope.liftPocket lift det)
  let base : IsoA (U (Pocket.unit d k)) (V (Pocket.unit d k)) :=
    (j.iso chair).trans (x.unit (j W)).symm
  -- In each observation we can identify the two functors:
  --  * for U, via the old measurement;
  --  * for V, via the readings of static lifts.
  let read (i : I) : AI (U.seq (t i).Γ') (V.seq (t i).Γ') :=
    ((t i).patch tr).symm.trans ((Periscope.patchRead lift det i).pre tr.send)
  -- Thus it would suffice to lift these identifications.
  have square i (b : S) :
      (via (t i).R ((t i).run b)).hom ≫ₐ ((read i).app (Pocket.passive d k b)).hom =
        (((t i).peek v).go z b).hom :=
    IsoA.hom_inv_seq ..
  have first i :
      (t i).Γ'.map base.hom = ((read i).app (Pocket.unit d k)).hom :=
    (via (t i).R ((t i).run (tUnit S))).hom_isIso.cancel_left.mp
      (((t i).at_unit chair z (valid i)).trans (square i _).symm)
  obtain ⟨e, he, eq⟩ :=
    extend gen base (fun i => (t i).Γ') (fun h => det h) read first

  -- Restrict to passive arrows and use the defining property of liftPocket.
  have passive {b c : S} (f : Mor b c) :
      V.map ((Pocket.passive d k).map f) = (x.left (j W)).map f :=
    (congrArg (Periscope.liftPocket lift det).map (tr.passive f)).trans
      (Periscope.lift_passive lift det f)
  let β : AI (((Pocket.passive d k).seq cast).seq j) (x.left (j W)) :=
    { app := fun b => e.app (Pocket.passive d k b)
      natural := fun f =>
        (e.natural ((Pocket.passive d k).map f)).trans (congrArg (_ ≫ₐ ·) (passive f)) }

  exact ⟨β, he, fun i b =>
    (congrArg (_ ≫ₐ ·) (eq i (Pocket.passive d k b))).trans (square i b)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Spectator
