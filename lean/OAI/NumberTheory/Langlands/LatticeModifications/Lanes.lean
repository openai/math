module

public import OAI.NumberTheory.Langlands.LatticeModifications.HatchJacket
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Raise
import OAI.NumberTheory.Langlands.LatticeModifications.Scope
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Punctual

/-!
# Maneuvers on a fixed palette

Horizontal station motion at one face; lateral track changes (new
records, decks), a crossing to another terrain, and back. Key point:
one can move between *given* ends, not just ends chosen jointly.
No need to fix albums beforehand with globally agreeable records,
even looping around chambers, for these comparisons.

Primitive maneuver at equal last tempo. By itself this gives no
path independence. Gauge/frame changes and other coherent horizontal
traffic are outside this API.
-/


@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Filter Supply Lander Author
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D} {H : Fleet R p}

  {b : Album x U} {border : Legend.Patch l}
  {a a' : b.Snap} {y y' : ℕ → S.QuakeShape}
  {t : Terrain l y} {u : Terrain l y'}
  {f g : Face} {j : ℕ} {J : S.Jog} {r : ℝ}

/-- Microphysical twins for a horizontal crossing.
On any single card on the palette we can book a solution on each side,
with record compatibility at rate `r`.

This is the only cross-plate-*terrain* condition here (besides
the geometric jog, so we can do the accounting). Intrinsic to a pair
of patch agendas & scales: no requirement on economic comparisons in
this predicate. -/
def Lander.Plate.Crosses (P : Plate l E s) (U : UFrame I) (g : Face)
    (t : Terrain l y) (u : Terrain l y') (r : ℝ) : Prop :=
  ∀ c : Card U, c.shape = g → c.tempo.Valid →
    ∃ m n,
      (P.film.patch (fun _ => t)).OK {c} m ∧
      (P.film.patch (fun _ => u)).OK {c} n ∧
      Theme.Records.Augment U g m g n r

namespace Author.Album.Snap

/-- Station authorized under some face, covering the nonempty palette
we want to use now. -/
structure Lane (a : b.Snap) (g : Face) : Prop where
  focus : ∃ f, a.InFocus f ∧ g ⊆ f
  covers : a.d.Covers g
  nonempty : g.Nonempty

abbrev lastTempo (a : b.Snap) := a.d.last.tempo

def sight (a : b.Snap) : Σ y, Terrain l y := ⟨_, a.t⟩

theorem Lane.fits (h : a.Lane g) : Terrain.Fits g a.t :=
  let ⟨_, foc, sub⟩ := h.focus
  foc.fits.mono sub

theorem Photo.Admitted.lane {p₀ : a.Photo} (h : p₀.Admitted border) :
    a.Lane p₀.g :=
  ⟨h.focus, h.covers, h.nonempty⟩

theorem Lane.mono (h : a.Lane g) (sub : f ⊆ g) (ne : f.Nonempty) :
    a.Lane f :=
  let ⟨_, foc, sub'⟩ := h.focus
  ⟨⟨_, foc, sub.trans sub'⟩, fun _ i => sub.trans (h.covers _ i), ne⟩

/-- Looking across one card bridge. -/
structure Pass (g : Face) (a a' : b.Snap) (r : ℝ) : Prop where
  source : a.Lane g
  target : a'.Lane g
  deck : a.d ⊆ a'.d
  cofinal : ∃ c ∈ a.d, ∀ c' ∈ a'.d, c'.tempo ≤ c.tempo
  rate : Theme.Records.Augment U g a.m g a'.m r

structure Track (g : Face) (a a' : b.Snap) : Prop extends Pass g a a' 1 where
  same : a.sight = a'.sight

/-- Three short track changes in one terrain. -/
def Sidestep (g : Face) (a a' : b.Snap) : Prop :=
  ∃ v w, Track g v a ∧ Track g v w ∧ Track g a' w

/-- One crossing at rate r (the jog relation itself, if any,
tracked separately: the inner snaps have the corresponding outer
terrains by Sidestep). -/
def Maneuver (g : Face) (a a' : b.Snap) (r : ℝ) : Prop :=
  ∃ v w, Sidestep g a v ∧ Sidestep g a' w ∧ Pass g v w r

theorem Sidestep.same (h : Sidestep g a a') : a.sight = a'.sight :=
  let ⟨_, _, l, m, r'⟩ := h
  l.same.symm.trans (m.same.trans r'.same.symm)

end Author.Album.Snap

namespace Theme

omit [GenericKit] in
open scoped Classical in
private theorem gluePair {T : Theme I} {A : T.Patch} {c k : Card U} {x y : T.Records}
    (hne : c ≠ k) (v : Deck.Valid ({c, k} : Deck U))
    (can : Agenda.Can A.agenda ({c, k} : Deck U))
    (xc : A.OK {c} x) (yk : A.OK {k} y) :
    ∃ m, A.OK {c, k} m ∧ Agree {c} x m ∧ Agree {k} y m := by
  obtain ⟨z, ok, both⟩ := Agenda.Can.glue v can (Finset.univ (α := Bool))
    (fun b => if b then {k} else {c}) (fun b => if b then y.plan else x.plan)
    (by rintro (_|_) _ <;> simp)
    (by rintro (_|_) _; exact xc.toOK; exact yk.toOK)
    (by
      rintro (_|_) _ (_|_) _ ⟨u, hu⟩
      · exact .refl _ _
      · simp only [↓reduceIte, Bool.false_eq_true, Finset.mem_inter, Finset.mem_singleton] at hu
        exact (hne (hu.1.symm.trans hu.2)).elim
      · simp only [↓reduceIte, Bool.false_eq_true, Finset.mem_inter, Finset.mem_singleton] at hu
        exact (hne (hu.2.symm.trans hu.1)).elim
      · exact .refl _ _)
  exact ⟨_, Patch.write_ok ok, (both false (Finset.mem_univ _)).symm,
    (both true (Finset.mem_univ _)).symm⟩

end Theme

namespace Author.Album

open Snap

@[implicit_reducible] private def cabin
    (b : Album x U) (t : Terrain l y) (d : Deck U) (m : (s.theme I).Records) : b.Snap :=
  { y := y, t := t, d := d, m := m }

namespace Enlisted

open CategoryTheory.Langlands

variable [LocalCore C] [SemTensor C] [TailTensor C]

variable (h : b.Enlisted border)
include h

private theorem park (a : b.Snap) {d : Deck U} {m : (s.theme I).Records}
    (la : a.Lane g) (foc : a.InFocus f)
    (fromLane : (cabin b a.t d m).Lane g)
    (ok : (P.film.patch (fun _ => a.t)).OK d m)
    (sub : d ⊆ a.d) (agr : Theme.Agree d m a.m)
    (cof : ∃ c ∈ d, ∀ c' ∈ a.d, c'.tempo ≤ c.tempo) :
    Track g (cabin b a.t d m) a where
  same := rfl
  source := fromLane
  target := la
  deck := sub
  cofinal := cof
  rate := ok.augments foc.ok foc.under.valid (fun _ e => e) rfl sub agr one_pos
    (.of_factors ((h.toRange.hearth h.warm foc.fits).fueled.mono foc.under.valid sub))

private theorem parkOne (la : a.Lane g) (c : Card U) (shape : c.shape = g)
    (tempo : c.tempo = a.lastTempo) (fresh : c.name ≠ a.d.last.name)
    (x : (s.theme I).Records) (xc : (P.film.patch (fun _ => a.t)).OK {c} x) :
    (cabin b a.t {c} x).Lane g ∧ Sidestep g a (cabin b a.t {c} x) := by
  classical
  obtain ⟨f, foc, gf⟩ := la.focus
  have under := foc.under
  have hearth := h.toRange.hearth h.warm foc.fits
  let k := a.d.last
  have km : k ∈ a.d := under.valid.last_mem under.nonempty
  have kv := under.valid.tempo k km
  have gk := la.covers k km
  change c.tempo = k.tempo at tempo
  let d : Deck U := {c, k}
  have cd : c ∈ d := by simp [d]
  have kd : k ∈ d := by simp [d]
  have vd : d.Valid := Deck.valid_pair (tempo.symm ▸ kv) kv (by
    rw [tempo]; exact ⟨le_rfl, kv.separated⟩) (shape.symm ▸ gk) fresh
  have cover : d.Covers g := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact shape.ge
    · exact Finset.mem_singleton.mp hz ▸ gk
  have ud : d.Under f := by
    refine ⟨vd, ⟨_, cd⟩, fun z hz => la.nonempty.mono (cover z hz), ?_⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact shape.le.trans gf
    · rw [Finset.mem_singleton.mp hz]
      exact under.sub k km
  have ems : ({k} : Deck U) ⊆ a.d := Finset.singleton_subset_iff.mpr km
  let A := P.film.patch (I := I) (fun _ => a.t)
  let y := A.write {k} a.m.plan
  have yk : A.OK {k} y :=
    Theme.Patch.write_ok (foc.ok.toOK.sub under.valid ems)
  have cLane {e : Card U} (he : e ∈ d) {n} (ok : A.OK {e} n) :
      (cabin b a.t {e} n).Lane g :=
    let sub := Finset.singleton_subset_iff.mpr he
    ⟨⟨_, ⟨foc.fits, ud.subset sub (Finset.singleton_nonempty _), ok, fun _ => rfl⟩, gf⟩,
     fun _ hz => cover _ (sub hz), la.nonempty⟩
  obtain ⟨m, ok, xc', yk'⟩ := Theme.gluePair
    (fun e => fresh (congrArg _ e)) vd
    (hearth.can ud fun _ _ => (foc.fits.const U).seasonIn _) xc yk
  let z := cabin b a.t d m
  have zf : z.InFocus f := ⟨foc.fits, ud, ok, fun _ => rfl⟩
  have zl : z.Lane g := ⟨⟨_, zf, gf⟩, cover, la.nonempty⟩
  have co (w : Card U) (hw : w ∈ d) : w.tempo = k.tempo :=
    (Finset.mem_insert.mp hw).elim
      (fun hw => hw.symm ▸ tempo) (congrArg _ ∘ Finset.mem_singleton.mp)
  refine ⟨cLane cd xc, cabin b a.t {k} y, z,
    h.park a la foc (cLane kd yk) yk ems (Agenda.Agree.refl _ _)
      ⟨k, Finset.mem_singleton_self _, fun _ hw => (under.valid.le_last hw).1⟩,
    h.park z zl zf (cLane kd yk) yk (Finset.singleton_subset_iff.mpr kd) yk'
      ⟨k, Finset.mem_singleton_self _, fun _ hw => (co _ hw).le⟩,
    h.park z zl zf (cLane cd xc) xc (Finset.singleton_subset_iff.mpr cd) xc'
      ⟨c, Finset.mem_singleton_self _, fun _ hw => (co _ hw).le.trans tempo.ge⟩⟩

theorem maneuver
    (la : a.Lane g) (la' : a'.Lane g) (tempo : a.lastTempo = a'.lastTempo)
    (cross : P.Crosses U g a.t a'.t r) :
    Maneuver g a a' r := by
  let c : Card U := ⟨a.lastTempo, g, a.d.last.name + a'.d.last.name + 1⟩
  have fresh : c.name ≠ a.d.last.name := by dsimp [c]; omega
  have fresh' : c.name ≠ a'.d.last.name := by dsimp [c]; omega
  have uc := la.focus.choose_spec.1.under
  obtain ⟨m, n, ok, ok', rate⟩ :=
    cross c rfl (uc.valid.tempo a.d.last (uc.valid.last_mem uc.nonempty))
  obtain ⟨lane, side⟩ := h.parkOne la c rfl rfl fresh m ok
  obtain ⟨lane', side'⟩ := h.parkOne la' c rfl tempo fresh' n ok'
  exact ⟨_, _, side, side', lane, lane', fun _ e => e,
    ⟨c, by simp [cabin], by simp [cabin]⟩, rate⟩

/-- The lane requirement is inhabited at any
valid tempo, for the geometry in question. In particular the two sides
do not require initial joint coordination of their decks. -/
theorem seats (ht : Terrain.Fits g t) (ne : g.Nonempty)
    (w : Tempo U) (hw : w.Valid) :
    ∃ a : b.Snap, a.sight = ⟨_, t⟩ ∧ a.Lane g ∧ a.lastTempo = w := by
  let c : Card U := ⟨w, g, 0⟩
  let d : Deck U := {c}
  have ud : d.Under g :=
    ⟨Deck.valid_singleton c hw, Finset.singleton_nonempty _, by simpa [d, c], by simp [d, c]⟩
  have hear := h.toRange.hearth h.warm ht
  have can := hear.can ud fun _ _ => (ht.const U).seasonIn _
  let a := cabin b t d ((P.film.patch fun _ => t).button d.tray)
  have foc : a.InFocus g :=
    ⟨ht, ud, Theme.Patch.ok_button ud.valid can, fun _ => rfl⟩
  refine ⟨a, rfl, ⟨⟨_, foc, le_rfl⟩, ?_, ne⟩, ?_⟩
  · intro k hk
    rw [Finset.mem_singleton.mp hk]
  · exact congrArg Card.tempo (Finset.mem_singleton.mp (ud.valid.last_mem ud.nonempty))

end Enlisted
end Author.Album
end OAI.NumberTheory.Langlands.LatticeModifications
