module

public import OAI.NumberTheory.Langlands.LatticeModifications.StageRightRaw.API
public import OAI.NumberTheory.Langlands.LatticeModifications.StageRight.Act
import OAI.NumberTheory.Langlands.LatticeModifications.Tale.Twin
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Installation

The stage-action installation theorem for Raw, proved through reading
and detection (compare `../PIT/Folio/Prompt/Cue/Plays/Steps`).

A `Tie` here says that in a specified packet, an arrow in the presentation
reads (in specified frames) as a given active arrow on wires. We tie every
relevant arrow to its raw reading. Ties are stable under action by a passive
object (`tie_act`) as well as under composition. This lets us read all the
equations of interest; equality of readings in high packets suffices.

Cf. Paper 4, calibration:1192–1206.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.StageRightRaw

open DG StageRight Tale Filter
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

private lemma tie_act {A C E : Ac} [Tensor A] [Abel E] [Measured E]
    {s : ActionA C A} {F : AF C E} {G : AF A E} {B : Active G} {len : A → ℝ}
    (z : B.Zoom len) (m : s.ModData z.act F)
    {x y : C} {u v : A} {i : Mor (F x) (G u)} {j : Mor (F y) (G v)} {f g}
    (h : Tie i j f g) (a) :
    Tie (twin m z.zip i a) (twin m z.zip j a) (s.map f (aid a)) (B.wr g a) := by
  apply (m.move x a).hom_isIso.cancel_left.mp
  unfold Tie at h
  dsimp only [twin]
  rw [← raₐ% m.natural, raₐ% IsoA.hom_inv, Mor.seq_assoc, raₐ% IsoA.hom_inv,
    Mor.seq_assoc, ← z.wr, ← raₐ% z.act.map_seq, ← raₐ% z.act.map_seq, h]

private lemma test {C D E : Ac} {F : AF C E} {G : AF D E} {x y : C} {p q : D}
    {i : Mor (F x) (G p)} {j : IsoA (F y) (G q)} {f h g l}
    (u : Tie i j.hom f g) (u' : Tie i j.hom h l) (a : g = l) : F.map f = F.map h :=
  u.test u' ⟨_, j.hom_inv⟩ a

private lemma rim_eq {C : Ac} {a b c d x y : C}
    {f : Mor a b} {g : Mor c d} {i : Mor a c} {j : Mor b d}
    (p : f ≫ₐ j = i ≫ₐ g) (u : IsoA c x) (v : IsoA d y) :
    f ≫ₐ j ≫ₐ v.hom = (i ≫ₐ u.hom) ≫ₐ u.inv ≫ₐ g ≫ₐ v.hom := by
  rw [raₐ% p, Mor.seq_assoc, raₐ% IsoA.hom_inv]

variable [Serre.Available.{0}] [Db.Law]

namespace Case

variable (c : Case) (L : Lab c.F) (m : Seal.Mode)

public abbrev generator := ((c.stamp.studio.stage L).gen m).pre c.j

public abbrev ob (x : c.J.Obj) : ((c.stamp.studio.stage L).sec m).C.triCat.ac :=
  (c.generator L m).obj x

public abbrev arr {x y} (e : c.J.edge x y) : Mor (c.ob L m x) (c.ob L m y) :=
  (c.generator L m).map e

variable {c L m}
variable {z : c.R.stock.A.Zoom (len _)} {k : Key z} {s : c.rig.Start L m}
variable (P : Player s k)

local notation "G" => c.rig.gauge L m
local notation "X" => c.ob L m
local notation "line" => c.arr L m

@[expose] public section

/-- Installation for threads. Through `seat`, the player's action by a thread
acts on the selected generators as prescribed on the raw graph, including on edges,
for thread-arrow actions and for monoidal constraints (at ordinary arrow level).
Also identify insertions of active arrows. Readings fix the seating uniquely. -/
structure Installation where
  seat (x : c.J.Obj) (a : c.thread) : IsoA (P.act (X x) (c.via a)) (X (c.attach x a))

  reading (x : c.J.Obj) (a : c.thread) (v : Mor (P.act (X x) (c.via a)) (X (c.attach x a))) :
    (∀ p (h : c.live x p), ((G).Γ p).map v ≫ₐ (s.frame (c.attach x a) p h).hom =
      (P.grow x p h (c.via a)).hom ≫ₐ c.R.stock.F.map (c.step x a p h).hom) ↔
    v = (seat x a).hom

  edge {x y} (e : c.J.edge x y) (a : c.thread) :
    P.act.map (line e) (aid (c.via a)) ≫ₐ (seat y a).hom =
      (seat x a).hom ≫ₐ line (c.plus e a)

  passive (x : c.J.Obj) {a b : c.thread} (f : Mor a b) :
    P.act.map (aid (X x)) (c.via.map f) ≫ₐ (seat x b).hom =
      (seat x a).hom ≫ₐ line (c.push x f)

  last (x : c.J.Obj) :
    P.act.map (aid (X x)) c.via.unit.hom ≫ₐ
      (seat x (tUnit _)).hom ≫ₐ line (c.drop x) =
    (P.act.unit _).hom

  join (x : c.J.Obj) (a b : c.thread) :
    P.act.map (seat x a).hom (aid (c.via b)) ≫ₐ
      (seat (c.attach x a) b).hom ≫ₐ line (c.combine x a b) =
    (P.act.assoc ..).hom ≫ₐ P.act.map (aid _) (c.via.mul a b).hom ≫ₐ
      (seat x (a ⊗ₒ b)).hom

  active (x : c.J.Obj) {a b} (f : c.Insertion a b) (hf : c.Holds f)
      (v : Mor (P.act (X x) (c.via a)) (P.act (X x) (c.via b))) :
    P.Sees x (c.aggregate f) v ↔
    v ≫ₐ (seat x b).hom = (seat x a).hom ≫ₐ line (c.enter x f hf)

end

variable (s) in
private lemma line_tie {x y} (e : c.J.edge x y) (p f g) :
    Tie (s.frame x p f).hom (s.frame y p g).hom (line e) (c.rig.edge e p f g) :=
  rim_eq (s.edge (c.j.map e) p f g) (c.rig.rim x p f) (c.rig.rim y p g)

private lemma tie_passive (x p f) {a b} (v : Mor a b) :
    Tie (P.grow x p f a).hom (P.grow x p f b).hom (P.act.map (aid (X x)) v)
      (c.R.stock.F.map (_ ◁ₐ v)) :=
  Tie.map (P.mod p) z.zip (Tie.id (s.frame x p f).hom) v

private lemma sees_passive (x : c.J.Obj) {a b} (v : Mor a b) :
    P.Sees x (c.R.stock.F.map v) (P.act.map (aid (X x)) v) := by
  intro p f
  rw [c.R.stock.A.wl_passive]
  exact tie_passive P x p f v

variable {P}

private lemma detect (h : P.Anchors)
    {x y a u} (i : IsoA (P.act (X x) a) u)
    {f g : Mor u (X y)}
    (e : ∀ᶠ p in c.stamp.studio.test.high, ((G).Γ p).map f = ((G).Γ p).map g) :
    f = g := by
  apply i.hom_isIso.cancel_left.mp
  apply (P.act.unit (X y)).inv_isIso.cancel_right.mp
  refine h.detect (x := c.j.obj x) (y := c.j.obj y) _ _ (e.mono ?_)
  intro p ep
  simp only [AF.map_seq, ep]

private lemma sees_tie {x a b} {f : c.R.stock.arr a b} {u} (h : P.Sees x f u) (p g) :
    Tie (P.grow x p g a).hom (P.grow x p g b).hom u (c.R.stock.A.wl _ f) :=
  h p g

public theorem Result.install {n} (r : c.Result) (w : c.stamp.studio.Valid L n)
    (h : P.Act) : Nonempty (Installation P) := by
  have high (x) : ∀ᶠ p in c.stamp.studio.test.high, c.live x p := w.tail (c.j.obj x)
  have seated (x a) : ∃ i : IsoA (P.act (X x) (c.via a)) (X (c.attach x a)), ∀ p f,
      Tie (P.grow x p f (c.via a)).hom (s.frame (c.attach x a) p f).hom i.hom
        (c.R.stock.F.map (c.step x a p f).hom) := by
    obtain ⟨mark, raw⟩ := r.insert x a
    obtain ⟨i, ei⟩ := h.seat mark
    refine ⟨i, fun p f => ?_⟩
    rw [← raw]
    exact ei p f f
  choose seat reading using seated

  -- The active comparison, forwards.
  have active (x : c.J.Obj) {a b} (f : c.Insertion a b) (hf : c.Holds f) (v)
      (e : P.Sees x (c.aggregate f) v) :
      v ≫ₐ (seat x b).hom = (seat x a).hom ≫ₐ line (c.enter x f hf) := by
    refine detect h.toAnchors (.refl _) ((high x).mono fun p g => ?_)
    exact test
      ((sees_tie e p g).seq (reading x b p g))
      ((reading x a p g).seq (line_tie s (c.enter x f hf) p g g))
      (r.insertArrow x f hf p g)

  refine ⟨{
    seat := seat
    reading := ?_
    edge := ?_
    passive := ?_
    last := ?_
    join := ?_
    active := ?_
  }⟩
  · intro x a v
    constructor
    · intro e
      refine detect h.toAnchors (.refl _) ((high x).mono fun p g => ?_)
      exact (test (reading x a p g) (e p g) rfl).symm
    · rintro rfl
      exact reading x a
  · intro x y e a
    refine detect h.toAnchors (.refl _) ?_
    filter_upwards [high x, high y] with p g g'
    exact test
      ((tie_act z (P.mod p) (line_tie s e p g g') (c.via a)).seq (reading y a p g'))
      ((reading x a p g).seq (line_tie s (c.plus e a) p g g'))
      (r.spectate e a p g g')
  · intro x a b f
    refine active x (c.static f) (c.holds_static f) _ ?_
    rw [c.aggregate_static]
    exact sees_passive P x _
  · intro x
    refine detect h.toAnchors (.refl _) ((high x).mono fun p g => ?_)
    exact test
      ((tie_passive P x p g c.via.unit.hom).seq
        ((reading x (tUnit _) p g).seq (line_tie s (c.drop x) p g g)))
      (Tie.last (P.mod p) z.zip (s.frame x p g).hom)
      (r.last x p g)
  · intro x a b
    refine detect h.toAnchors (P.act.assoc (X x) (c.via a) (c.via b)).symm
      ((high x).mono fun p g => ?_)
    exact test
      ((Tie.map (P.mod p) z.zip (reading x a p g) (aid (c.via b))).seq
        ((reading (c.attach x a) b p g).seq (line_tie s (c.combine x a b) p g g)))
      ((Tie.join (P.mod p) z.zip (s.frame x p g).hom (c.via a) (c.via b)).seq
        ((tie_passive P x p g (c.via.mul a b).hom).seq (reading x (a ⊗ₒ b) p g)))
      (r.join x a b p g)
  · intro x a b f hf v
    refine ⟨active x f hf v, fun e => ?_⟩
    obtain ⟨u, hu⟩ := h.static x _ (c.supports_aggregate hf)
    have : v = u := (seat x b).hom_isIso.cancel_right.mp
      (e.trans (active x f hf u hu).symm)
    exact this.symm ▸ hu

end Case
end OAI.NumberTheory.Langlands.LatticeModifications.StageRightRaw
