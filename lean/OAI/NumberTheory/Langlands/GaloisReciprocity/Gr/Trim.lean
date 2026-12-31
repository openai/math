module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.API
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.WarpBasic
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.Surge

/-!
# Packaging the target at a trimmed scene
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Gr

open scoped Ac

open ArithmeticIntersections Arith Mixed
open Filter
open scoped Topology

variable {I : Type} {U : UFrame I} {A : I → Base} {B : Base}
  {r : Base.Relay U A B} {n : I → ℕ}

/-- The remaining offset data once the core of the tape is fixed. -/
structure Trim (B : Base) (X : ℝ → B.R.Bundle) where
  S : Box 0.54 → ℝ → B.R.Bundle
  ev D w : Mor (S D w).obj (X w).obj
  res D E w : Mor (S E w).obj (S D w).obj
  radT (p : Nat.Primes) u w : Mor (X w).obj (X u).obj
  radS (p : Nat.Primes) D u w : Mor (S D w).obj (S D u).obj
  cross p D E w a b : Mor (B.P.reduce p a b (S E w).obj) (B.P.reduce p a b (S D w).obj)

@[instance_reducible]
def Trim.tape {X} (t : Trim B X) : ETape B.P 0.54 :=
  ⟨⟨1, X⟩, t.S, t.ev, t.res, t.radT, t.radS, t.cross⟩

namespace Scene

variable (s : Scene r n)

abbrev box (w : ℝ) (D : Box 0.54) : (s.rail w).Cuts :=
  fun i => (s.s i).box w D

abbrev Trim := Gr.Trim B s.final.X

structure Polished (t : s.Trim) : Prop where
  laws : t.tape.Laws
  rad p {u w} : 0 ≤ u → u ≤ w →
    s.final.rad w u (Finsupp.single p (w-u)) = t.tape.radT p u w
  box {w} : 0 ≤ w → ∀ D, s.final.box w D = (t.tape.evG D w).range

variable [∀ i, (A i).R.Coherent] [∀ i, (A i).R.Complete]
  [∀ i p, ((A i).prime p).canSpec.Good]

/-- Input box tests succeeded. -/
structure Slots : Prop where
  read {w} : 0 ≤ w → ∀ D, (s.rack w).Read (s.box w D) (s.final.box w D)
  rank {w} (D : Box 0.54) : D.mass < w → ∀ᶠ i in U.f, rk (s.box w D i) = D.mass
  level {w} : 0 ≤ w → ∀ D, s.Level w (s.box w D)
  ceiling {w} : 0 ≤ w → ∀ D, ∃ u, (s.rail w).Ceiling U (s.box w D) u
  flat {w} : 0 ≤ w → ∀ D p a b, (s.rail w).Flat U p a b s.k (s.box w D)

end Scene

namespace Reel

variable {V : ∀ i, View (A i)} {S : Source V} (R : Reel r S)

@[instance_reducible]
def target (t : R.scene.Trim) : Target V B where
  t := t.tape
  Raw w := (R.scene.rack w).Raw
  span w := (R.scene.rack w).span
  gut w x := (R.scene.rack w).dry (R.dry w x)
  wet w p a b x := (R.scene.rack w).wet p a b (R.wet w p a b x)
  lift w u f := (R.scene.rack w).lift (R.scene.rack u) (R.lift f)
  push w u f := (R.scene.rack w).push (R.scene.rack u) (R.lift f)

variable [∀ i, (A i).R.Coherent] [∀ i, (A i).R.Complete] [GoodModelAPI]

namespace Good

variable {R} (h : R.Good) {t : R.scene.Trim}

omit [GoodModelAPI] [∀ i, (A i).R.Coherent] [∀ i, (A i).R.Complete] in
private theorem congr_lift {w u} {f g : Arrows V w u} (he : ∀ᶠ i in U.f, f i = g i) :
    ∀ᶠ i in U.f, R.lift f i = R.lift g i :=
  he.mono fun i => congrArg ((R.e i).map w u)

include h

theorem arrows (hs : Slides r) (ht : R.scene.Polished t) :
    ArrowLaws U S (R.target t) where
  lift_congr {w u _ _} hf he :=
    (R.scene.rack w).lift_congr (R.scene.rack u) (h.admits hf) (congr_lift (R := R) he)
  push_congr {w u _ _} hf he :=
    (R.scene.rack w).push_congr (R.scene.rack u) (h.admits hf) (congr_lift (R := R) he)
  lift_id {w} hw :=
    (congrArg ((R.scene.rack w).lift (R.scene.rack w)) (funext fun i => (R.e i).map_id w)).trans
      ((R.scene.rack w).lift_id (h.ready hw).active)
  push_id {w} hw :=
    (congrArg ((R.scene.rack w).push (R.scene.rack w)) (funext fun i => (R.e i).map_id w)).trans
      ((R.scene.rack w).push_id (h.ready hw).active)

  lift_comp {w u v f g} hf hg :=
    (congrArg ((R.scene.rack w).lift (R.scene.rack v))
      (funext fun i => (R.e i).map_seq w u v (f i) (g i))).trans
        ((R.scene.rack w).lift_seq (R.scene.rack u) (R.scene.rack v) (h.admits hf) (h.admits hg))
  push_comp {w u v f g} hf hg :=
    (congrArg ((R.scene.rack w).push (R.scene.rack v))
      (funext fun i => (R.e i).map_seq w u v (f i) (g i))).trans
        ((R.scene.rack w).push_seq (R.scene.rack u) (R.scene.rack v) (h.admits hf) (h.admits hg))
  lift_rad p {u w} hu e :=
    (congrArg ((R.scene.rack w).lift (R.scene.rack u))
      (funext fun i => (R.e i).rad p hu e)).trans (ht.rad p hu e)
  push_sup {w u _} hf := (R.scene.rack w).push_sup (R.scene.rack u) (h.admits hf)
  push_gap {w u _} hf := (R.scene.rack w).push_gap (R.scene.rack u) (h.admits hf)
  push_visible {w u _ _} hf hx :=
    ((R.scene.rack w).push_visible (R.scene.rack u) (h.admits hf) _ hx).1
  send_push {w u _ _} hf hx :=
    ((R.scene.rack w).push_visible (R.scene.rack u) (h.admits hf) _ hx).2
  push_gut {w u f} hf x := by
    refine ((R.scene.rack w).push_dry (R.scene.rack u) (h.admits hf) (R.dry w x)).trans_eq ?_
    exact congrArg (R.scene.rack u).dry (funext fun i => (R.e i).push_dry w u (f i) (x i))

  lift_wet {w u f} hf p a b x := by
    refine ((R.scene.rack w).push_wet (R.scene.rack u) (h.admits hf) p a b
      (R.wet w p a b x)).trans_eq ?_
    exact congrArg ((R.scene.rack u).wet p a b)
      (funext fun i => (R.e i).push_wet w u (f i) p a b (x i))
  slide_wet {w} hw p {a b c d} ha hb x := by
    refine ((R.scene.rack w).slide hs (h.ready hw).active p ha hb
      (R.wet w p a b x)).trans_eq ?_
    exact congrArg ((R.scene.rack w).wet p c d) (funext fun i => (R.e i).slide w p ha hb (x i))

theorem translates : Translate (R.target t) where
  translate_wet {w} hw p {a b c d} e x :=
    ((R.scene.rack w).translate (h.ready hw).active p e (R.wet w p a b x)).trans
      (congrArg ((R.scene.rack w).wet p c d) (funext fun i => (R.e i).translate w p e (x i)))

end Good

end Reel

end OAI.NumberTheory.Langlands.GaloisReciprocity.Gr
