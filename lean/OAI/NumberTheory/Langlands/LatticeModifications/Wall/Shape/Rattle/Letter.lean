module

import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Trundle
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bonfire
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clear

/-!
# Reading widths on a chamber price model through the recut

Here to *activate* RattleRoof's lemmas, showing reach even at that
precise gate. Gate covers, restrict/pull detects via restriction,
frames through roll, arrived and tied strings.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle
open AG Space _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {r : S.Rattle}
  {A : Ordnance S} {B : Ordnance r.dst} {m n : ℕ} {f : r.Flame A}
  {O : Layer S} {X : A.Cell O}

/-- Arrival of a frame at that gate: the recut really gives a pair of tied strings
(use `tied_unique` if specific Tied strings have already been selected). -/
def Roll.Touch {M : Model (Layer.plain S 1) A.T} (p : r.Roll A M B m n)
    {V : Space R.k} {v : V ⟶ X.M.space} (σ : Portico.Shift X.M v p.spool p.src) : Prop :=
  ∀ {F : FieldOver R.toGround} {C : Scene S F} {D : Scene r.dst F} {t}
      (_h : A.Active C t) (_ag : r.Agrees C D) {x : C.Framed} {g : Setting R}
      {i : Reading g O} {d z} (hx : X.M.Arrived i t x.pilot d z),
    r.Open C ∧
    ∃ (y : D.Framed) (u : X.M.port v R.home), r.Tied x.strings y.strings ∧
      (X.M.gate v).app u = hx.root.pt ∧
      p.label.app (σ.sp.app u) = (S.forget le_top).app x.pilot.badge.data ∧
      p.label'.app (σ.sp.app u) = (r.dst.forget le_top).app y.pilot.badge.data

/-- Witness: width polarization identities on this gate *and*
valuation readout through this gate. -/
structure Roll.Letter (p : r.Roll A f.M B m n) (hx : f.On X) where
  V : Space R.k
  v : V ⟶ X.M.space
  σ : Portico.Shift X.M v p.spool p.src
  square : IsPullback (X.M.gate v) σ.sp σ.map.special.map p.gate
  surj : ZarSurj (X.M.gate v)
  detects : Function.Injective (EPicR.pull (X.M.special.gd.restrictMap (X.M.gate v)))
  em : (1 : ℕ∞) ≤ m
  en : (1 : ℕ∞) ≤ n
  left (w) : EPicR.pull (X.M.special.gd.restrictMap (X.M.gate v)) (X.farm.hrz w) =
    EPicR.pull σ.spMap (EPicR.pull p.left (EPicR.pull (S.forgetMap em) (S.widthPrice w)))
  right (w) : EPicR.pull (X.M.special.gd.restrictMap (X.M.gate v))
      (f.right X hx (w ∘ r.perm)) =
    EPicR.pull σ.spMap (EPicR.pull p.right (EPicR.pull (r.dst.forgetMap en) (r.dst.widthPrice w)))
  touch : p.Touch (X := X) σ

private lemma ofTouch (p : r.Roll A f.M B m n) (hf : p.Fair f) (ok : f.Ok)
    (hx : f.On X) (body : A.Body) (hi : m ≤ O.level)
    (ht : ∀ (V : Space R.k) (v : V ⟶ X.M.space)
      (σ : Portico.Shift X.M v p.spool p.src),
      IsPullback (X.M.gate v) σ.sp σ.map.special.map p.gate →
      p.Touch (X := X) σ) :
    Nonempty (p.Letter (f := f) hx) := by
  suffices ∃ (V : Space R.k) (v : V ⟶ X.M.space)
      (σ : Portico.Shift X.M v p.spool p.src),
      IsPullback (X.M.gate v) σ.sp σ.map.special.map p.gate by
    obtain ⟨V, v, σ, sq⟩ := this
    have em : (1 : ℕ∞) ≤ m := by exact_mod_cast p.one_le
    have en : (1 : ℕ∞) ≤ n := by exact_mod_cast p.npos
    have surj := p.across_surj (X := X) (f := f) σ
    exact ⟨⟨V, v, σ, sq, surj, restrict_detects surj _, em, en,
      p.across_left (X := X) (f := f) σ em, p.across_right σ en hf ok hx body, ht _ _ _ sq⟩⟩
  obtain ⟨a, eqn, h⟩ := hx.spool p.one_le hi
  have unit : a.layer.e = 1 := by rw [eqn]; rfl
  refine ⟨_, _, Portico.shiftPB _ p.arch.cover a unit h, ?_⟩
  exact Portico.square_sp_shiftPB p.arch.cover a unit h

theorem Bonfire.letter [ChartedAPI R.k] {o : r.Spark A} (b : r.Bonfire o)
    (body : A.Body) (ab : r.Match A B) (pos : 1 ≤ n) (e : n + 3 ≤ m)
    (extra : R.n + 3 ≤ m) (hi : m ≤ O.level) (hx : b.f.On X) :
    Nonempty ((b.roll ab pos e).Letter (f := b.f) hx) := by
  refine ofTouch (b.roll ab pos e) (b.fair ab pos e extra) b.ok hx body hi ?_
  intro V v σ sq F C D t act ag x g i d z arrived
  obtain ⟨y, u, play, ha⟩ := b.across_arrival ab pos e act ag arrived σ sq
  exact ⟨act.rattle_open b.sound.valid, y, u, play.tied, ha⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle
