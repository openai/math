module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Console
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Rare
import OAI.NumberTheory.Langlands.GaloisReciprocity.AdjoinOps

/-!
# Crossing commutator

Row and column use different marker alphabets. Column tap nearly normalizes
row plucks, up to a marker shear fixing the input. A residual rare gate may
be fully arbitrary on bad labels; we just use the calmness bound there.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

variable {A B C Y : Alphabet} {S : Static}
open Lab

lemma run_product (X : Screen S) (x : X.Flag A) (w : S.Flag B)
    {A' B'} (k : A.Gate A') (l : B.Gate B') :
    X.run (k.prod l).port (X.adjoin x w) =
      X.adjoin (X.run k.port x) (S.run l.port w) :=
  X.run_prod_adjoin _ _ k.port l.port

lemma run_compose (R : Rack) (x : R.Flag A) (k : A.Gate B) (l : B.Gate C) :
    R.run (k.trans l).port x = R.run l.port (R.run k.port x) :=
  R.run_trans k.port l.port x

def turn (A B C : Alphabet) : ((A.prod B).prod C).Gate ((A.prod C).prod B) :=
  (Gate.assoc A B C).trans (((Gate.refl A).prod (Gate.swap B C)).trans (Gate.assoc A C B).symm)

variable (X : Screen S) (x : X.Flag A)

lemma turn_adjoin (d : S.Flag B) (w : S.Flag C) :
    X.run (turn A B C).port (X.adjoin (X.adjoin x d) w) = X.adjoin (X.adjoin x w) d := by
  rw [turn, run_compose, Screen.assoc_adjoin, run_compose, run_product,
    Static.swap_adjoin, Port.port_refl, Rack.run_refl, ← Screen.assoc_adjoin,
    Rack.run_port_symm]

lemma turn_apply (x : (A.prod B).prod C) :
    turn A B C x = ((x.1.1,x.2),x.1.2) := rfl

variable [AddCommGroup C] (p : Port Y A) (r : Y → C) (w : S.Flag C)

def bend (X : Screen S) (p : Port Y A) (r : Y → C) (w : S.Flag C) (x : X.Flag A) :=
  dist (X.adjoin x w) (X.run (pluck p r).port (X.adjoin x w))

lemma bend_adjoin (d : S.Flag B) :
    bend X (p.trans (.left A B)) r w (X.adjoin x d) = bend X p r w x := by
  have braid : (pluck (p.trans (.left A B)) r).trans (turn A B C) =
      (turn A B C).trans ((pluck p r).prod (.refl B)) :=
    Gate.ext fun _ => by simp [turn_apply, pluck_apply]
  unfold bend
  rw [← X.dist_run (turn A B C).port, ← run_compose _ _ (pluck ..), braid,
    run_compose, turn_adjoin, run_product, Port.port_refl, Rack.run_refl,
    Screen.dist_adjoin_left]

variable (lin : B → C)

lemma shove_apply (x : B.prod C) : shove lin x = (x.1, x.2 - lin x.1) := rfl

lemma pluck_fixes (d : S.Flag B)
    (hw : S.run (shove lin).port (S.screen.adjoin d w) = S.screen.adjoin d w) :
    X.run (pluck (.right A B) lin).port (X.adjoin (X.adjoin x d) w)
      = X.adjoin (X.adjoin x d) w := by
  have braid : (pluck (.right A B) lin).trans (.assoc ..) =
      (Gate.assoc ..).trans ((Gate.refl A).prod (shove lin)) :=
    Gate.ext fun _ => by simp [pluck_apply, shove_apply]
  apply X.run_injective (Gate.assoc ..).port
  rw [← run_compose, braid, run_compose, Screen.assoc_adjoin, run_product, hw,
    Port.port_refl, Rack.run_refl]

variable [AddCommGroup Y] (c : B → Y)

def residual :=
  shove (fun x : A.prod B => r (p.get x.1 + c x.2) - (r (p.get x.1) + lin x.2))

lemma swing :
    let k := (tap p c).symm.prod (.refl C)
    let g := pluck (p.trans (.left A B)) r
    (k.trans g).trans k.symm = ((residual p r lin c).trans (pluck (.right A B) lin)).trans g := by
  apply Gate.ext
  intro x
  simp [pluck_apply, tap_apply, tap_symm, residual, shove_apply]
  abel_nf

lemma bend_tap (d : S.Flag B)
    (hw : S.run (shove lin).port (S.screen.adjoin d w) = S.screen.adjoin d w)
    {q : Rare} {e : ℝ} (hc : Calm X.toRack q (X.adjoin (X.adjoin x d) w) e)
    (hr : q _ (residual p r lin c)) :
    bend X (p.trans (.left A B)) r w (X.run (tap p c).symm.port (X.adjoin x d)) ≤
      bend X p r w x + e := by
  let y := X.adjoin (X.adjoin x d) w
  let k := (tap p c).symm.prod (.refl C)
  let g := pluck (p.trans (.left A B)) r
  let f := pluck (.right A B) lin
  have hy : X.run k.port y = _ := run_product ..
  rw [Port.port_refl, Rack.run_refl] at hy
  rw [← bend_adjoin X x p r w d, bend, ← hy, ← X.dist_run k.symm.port,
    Rack.run_port_symm, ← run_compose _ _ k, ← run_compose, swing p r lin c,
    run_compose, run_compose]
  refine (dist_triangle _ (X.run g.port y) _).trans (add_le_add le_rfl ?_)
  rw [Rack.dist_run]
  have fix : X.run f.port y = y := pluck_fixes X x w lin d hw
  conv_lhs => lhs; rw [← fix]
  rw [Rack.dist_run]
  simpa only [Pitch.portMotion, Rack.run_refl] using hc (.refl _) _ hr

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
