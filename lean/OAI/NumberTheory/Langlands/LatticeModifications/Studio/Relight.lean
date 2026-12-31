module

public import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Relit
public import OAI.NumberTheory.Langlands.LatticeModifications.Sightline
public import OAI.NumberTheory.Langlands.LatticeModifications.Mint.Tails

/-!
# Relighting a Studio along an AF

Used when the issuer and its measurements live in a second heart.
We can construct in the relit studio instead. On choosing a Mint Y
there (so measuring via its restriction in the original studio), this
does not change the venue, the seed objects or readings with frames, up
to the comparisons displayed here.

No XP-specific assumptions; core claim over Valid.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Studio

open _root_.CategoryTheory DG

variable {ι : Type} (U : Studio ι) {H : Heart} (f : AF U.heart.C H.C)

variable (L : Lab ι) (c : Seal.Mode) {Y : Mint H}

/-- Identification with the relit studio's generated venue (with compatibility
on generators as well as readings). The desired square on frames can then
be obtained by choosing a frame. -/
structure BeamLink (Y : Mint H) where
  F : ((U.stage L).sec c).C.Obj ⥤ (((U.relight f).stage L).sec c).C.Obj
  [equiv : F.IsEquivalence]
  card : ((U.stage L).gen c).post F ≅ ((U.relight f).stage L).gen c
  view : U.sight L c (Y.withView f) ≅ F ⋙ (U.relight f).sight L c Y

set_option backward.isDefEq.lazyProjDelta false

namespace BeamLink

attribute [instance] equiv
variable {U f L c} (b : BeamLink U f L c Y)
local notation "V" => U.relight f

def lit (s : U.Sightline L c (Y.withView f)) : (V).Sightline L c Y :=
  s.ofIso (Graph.Rep.isoPost b.card.symm _ ≪≫ ((U.stage L).gen c).postIso b.view.symm)

abbrev gen (i) : b.F.obj (((U.stage L).gen c).obj i) ≅ (((V).stage L).gen c).obj i :=
  Graph.Rep.isoAt b.card i

abbrev sees (p) : U.seen L c (Y.withView f) p ≅ b.F ⋙ (V).seen L c Y p :=
  Functor.isoWhiskerRight b.view ((evaluation ..).obj p)

lemma lit_iso (s : U.Sightline L c (Y.withView f)) i p h :
    (b.lit s).iso i p h =
      (((V).seen L c Y p).mapIso (b.gen i).symm ≪≫ ((b.sees p).app _).symm)
        ≪≫ s.iso i p h := rfl

lemma sq (s : U.Sightline L c (Y.withView f)) i p h :
    (b.sees p).hom.app _ ≫ ((V).seen L c Y p).map (b.gen i).hom ≫ ((b.lit s).iso i p h).hom =
      (s.iso i p h).hom := by
  rw [lit_iso]
  let m := ((V).seen L c Y p).mapIso (b.gen i)
  let n := (b.sees p).app (((U.stage L).gen c).obj i)
  have aux {a v x y : Y.metal.C.Obj} (k : a ≅ v) (j : v ≅ x) (f : a ⟶ y) :
      k.hom ≫ j.hom ≫ (j.inv ≫ k.inv) ≫ f = f := by simp
  exact aux n m (s.iso i p h).hom

end BeamLink

theorem beamLink {U : Studio ι} {L : Lab ι} {f : AF U.heart.C H.C}
    [CanvasLaw] {k} (u : U.Valid L k)
    (hf : f.Scales 1) (y : Y.Good 1) (c : Seal.Mode) :
    Nonempty (BeamLink U f L c Y) := by
  let A := U.stage L
  let V := U.relight f
  let B := V.stage L
  have v : V.Valid L k := u.relit hf.exact
  -- The shadow (epsilon choice of generator portraits) is defined on the same data.
  have w := (u.look c (y.withView hf)).of_iso (v.look c y).gen.some.symm
  let F := A.go c (B.sec c).P.price (B.gen c)
  obtain ⟨a, e⟩ := u.ready.lift (A := A) (r := 1) (F := U.look (Y.withView f) L c) (g := B.gen c)
    (fun _ hz => v.ready.complete c hz)
    (fun _ hz => c.complete ((v.priced y).complete (v.inside hz))) (v.look c y).shows
    (by simpa only [one_mul] using! w)
  have : IsIso F := u.ready.iso_of_split v.ready (.id _) a
    (A.gen c) a.gen.some (.refl _)
  let through :
      (U.look (Y.withView f) L c).h ≅ F.h ⋙ (V.look Y L c).h :=
    eqToIso (congrArg DMap.h e.symm) ≪≫ DMap.hComp _ _
  exact ⟨{
    F := F.h
    card := a.gen.some
    view := Functor.isoWhiskerRight through _
  }⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Studio
