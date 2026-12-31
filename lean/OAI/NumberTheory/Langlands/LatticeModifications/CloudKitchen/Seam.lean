module

public import OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen.Weather
import OAI.NumberTheory.Langlands.LatticeModifications.BookMap

/-!
# Selvedge: the seam at a vintage subdeck

If the old grain stock stays vintage through a re-issuance, the
old cells retain their formulas through **binary** columns.
Not just agreement of page objects.

For use in the P5 literal arity station provenance, and in the P4 Sleeve.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen

open scoped Ac
open Supply Vacuum Filter Costume Dust Needle Soot

set_option autoImplicit false

variable {K : Ac.{0}} [Tensor K]

/-- Congruence for emission in Chart. -/
private lemma push {N : Ac.{0}} [Tensor N] (G : TFun K N)
    {X Y X' Y' : K} {Z Z' : N}
    {f : Mor Y (bip X X ⊗ₒ Y)} {f' : Mor Y' (bip X' X' ⊗ₒ Y')}
    {p : Mor (G X) Z} {p' : Mor (G X') Z'}
    (x : X = X') (y : Y = Y') (t : ArrowEq f f') (s : ArrowEq p p') :
    ArrowEq
      (G.map f ≫ₐ (G.mul ..).inv ≫ₐ ((G.bipIso ..).hom ≫ₐ bip.map p p) ▷ₐ G Y)
      (G.map f' ≫ₐ (G.mul ..).inv ≫ₐ ((G.bipIso ..).hom ≫ₐ bip.map p' p') ▷ₐ G Y') := by
  cases x; cases y; cases t; cases s; exact .rfl

variable {E : Costumer K}
  {I : Type} {U : UFrame I} {T : Theme I}
  {x : Yearly E T} {v : ∀ i, (x i).View}
  {A : T.Patch} {m n : T.Records} {d D : Deck U}
  {ar : Arity} {old : Bands} {L : Ribbon K} {R : Roll x n}

/-- Alignment through binary pages across original and literal presentation.

Use `../Dust/WovenClosure` for ChartKit. -/
theorem Receipt.seam [ChartKit] (h : Receipt d D A m n x v ar old L R)
    (past : ∀ᶠ i in U.f, ∀ j ∈ (d.tray i).badges.powerset, old j) :
    ∀ᶠ i in U.f,
      let tray := (m i).tray
      let B := tray.badges
      let w := (x i).weave (m i)
      Mill.Agrees B (E.mill tray) (R i).issue ∧
      Mill.Agrees B w.toMill (R.pages i).toMill ∧
      Weave.Same B w (R.pages i) := by
  filter_upwards [h.records,h.year,past,h.same past] with i hr yr o s
  obtain ⟨e,_,ms,ns,b⟩ := hr
  have g := (h.tall i).agrees ms ns b
  rw [← e] at s
  have t := (ChartKit.law _ _).agrees g
  have u := t.base.trans s.base
  have k := t.carrier.trans s.carrier
  obtain ⟨_,q⟩ := yr.replaced
  have broad := Finset.powerset_mono.mpr
    (Tray.badges_mono (Deck.tray_mono h.sub i))
  have sub : (m i).tray.badges.powerset ⊆ vintage old (D.tray i).badges := by
    rw [e]
    exact fun j l => vintage_iff.mpr ⟨broad l,o j l⟩
  have raw : Mill.Agrees (m i).tray.badges (E.mill (m i).tray) (R i).issue :=
    ⟨g.ambient.base, g.ambient.carrier.trans (q.keeps.carrier.mono sub).symm,
      fun z j a => (g.ambient.turn z j a).trans (q.keeps.turn (z.trans sub) j a).symm⟩
  exact
    ⟨raw,
      ⟨u,k,fun z j a =>
        let mbr := Finset.mem_powerset.mp (z a)
        push _ (raw.base.obj mbr) (raw.carrier.obj z) (raw.turn z j a) (g.base mbr).down⟩,
      ⟨u,k, fun f => (t.inc f).trans (s.inc f),
         fun f => (t.retract f).trans (s.retract f)⟩⟩

/-- At formula compatibility across the selvedge,
the carrier change into Gram columns is only a
tensor-compatible iso. See also `Gram.proj_mul`,
`Gram.proj_unit`. -/
theorem vintage_iso {w : Weave K Badge} {g : Gram w.toMill ar}
    {B} (tr : Gram.Traced (w := w) g B) {H}
    (fit : H ⊆ B.powerset) (one : ∀ j ∈ H, ar j = 1)
    (d : Dot ar) : (g.proj H d).IsIso := by
  have c := tr.covers fit
  obtain ⟨i,r⟩ := c.lift (AF.id K) (fun _ => aid _) (fun _ _ _ => rfl)
  refine ⟨i,c.ext (AF.id K) (fun e => ?_),r d⟩
  have : g.proj H d = g.proj H e := by
    refine c.reads fun j z => ?_
    generalize d j = x; generalize e j = y
    revert x y
    rw [one j z]
    exact fun _ _ => Subsingleton.elim (α := Fin 1) _ _
  erw [Mor.seq_assoc,r,Mor.seq_aid,Mor.aid_seq]
  exact this

end OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen
