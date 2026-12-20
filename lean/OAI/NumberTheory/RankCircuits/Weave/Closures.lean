/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Weave.Settled
public import OAI.NumberTheory.RankCircuits.Weave.Soft

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096


open Obj.Flag

section

namespace RadialView.Pieced

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj} {P : RadialView V}
variable {g : Scale} {X Y : V.Flag}

theorem soft (x : P.Pieced g X) (t) : X.SoftVia g (P t) X := x t

theorem slice (x : P.Pieced g X) (a b) : X.SoftVia g (P.slice a b) X :=
  (x.soft b).sub (x.soft a)

theorem weaken (x : P.Pieced g X) {h : Scale} (e : h ≤ g) : P.Pieced h X :=
  fun t => (x.soft t).weaken e

theorem of_cut (x : X.Fits g) (e : ∀ t, P.Split g (X.cut t)) :
    P.Pieced g X :=
  fun i => SoftVia.of_cut x x fun t => e t i

theorem const (a ma) :
    P.Pieced g (V.const a ma) :=
  fun _ => SoftVia.const a ma

theorem zero :
    P.Pieced g 0 :=
  fun _ => SoftVia.zero

theorem congr (x : P.Pieced g X) (d : g.Tiny (X.d₁ Y).val) :
    P.Pieced g Y :=
  fun i => (x.soft i).congr d d

theorem sup (x : P.Pieced g X) (y : P.Pieced g Y) :
    P.Pieced g (X ⊔ Y) :=
  fun i => (x.soft i).sup (y.soft i)

theorem inf (x : P.Pieced g X) (y : P.Pieced g Y) :
    P.Pieced g (X ⊓ Y) :=
  fun i => (x.soft i).inf (y.soft i)

theorem add (x : P.Pieced g X) (y : P.Pieced g Y) :
    P.Pieced g (X + Y) :=
  fun i => (x.soft i).plus (y.soft i)

theorem clip (x : P.Pieced g X) (a ma) :
    P.Pieced g (X.clip a ma) :=
  fun i => (x.soft i).clip a ma

theorem shift (x : P.Pieced g X) (a ma) :
    P.Pieced g (X.shift a ma) :=
  fun i => (x.soft i).shift a ma

theorem scale (x : P.Pieced g X) {a ma} (m : g.Mod a) :
    P.Pieced g (X.scale a ma) :=
  fun i => (x.soft i).scale m

theorem seg (x : P.Pieced g X) (y : P.Pieced g Y) (t) :
    P.Pieced g (X.seg Y t) :=
  fun i => (x.soft i).seg (y.soft i) t

end RadialView.Pieced

end

variable {z : Station} {V : z.C.Obj} {P : RadialView V}
variable {v : z.mat → V ⟶ₕ V} {g : Scale} {X Y : V.Flag}

namespace ScalarSettledFor

theorem soft (x : ScalarSettledFor z v g X) (i : z.k.K)
    (m : g.Mod (z.price (z.scalar i))) : X.SoftVia g (v (z.scalar i)) X := x i m

theorem weaken (x : ScalarSettledFor z v g X) {h : Scale} (e : h ≤ g) :
    ScalarSettledFor z v h X :=
  fun i _ => (x.soft i (by trop)).weaken e

theorem of_cut (x : X.Fits g) (e : ∀ t, ScalarStableFor z v g (X.cut t)) :
    ScalarSettledFor z v g X :=
  fun i m => SoftVia.of_cut x x fun t => e t i m

theorem const (a ma) :
    ScalarSettledFor z v g (V.const a ma) :=
  fun _ _ => SoftVia.const a ma

theorem zero :
    ScalarSettledFor z v g 0 :=
  fun _ _ => SoftVia.zero

theorem congr (x : ScalarSettledFor z v g X) (d : g.Tiny (X.d₁ Y).val) :
    ScalarSettledFor z v g Y :=
  fun i h => (x.soft i h).congr d d

theorem sup (x : ScalarSettledFor z v g X) (y : ScalarSettledFor z v g Y) :
    ScalarSettledFor z v g (X ⊔ Y) :=
  fun i h => (x.soft i h).sup (y.soft i h)

theorem inf (x : ScalarSettledFor z v g X) (y : ScalarSettledFor z v g Y) :
    ScalarSettledFor z v g (X ⊓ Y) :=
  fun i h => (x.soft i h).inf (y.soft i h)

theorem add (x : ScalarSettledFor z v g X) (y : ScalarSettledFor z v g Y) :
    ScalarSettledFor z v g (X + Y) :=
  fun i h => (x.soft i h).plus (y.soft i h)

theorem clip (x : ScalarSettledFor z v g X) (a ma) :
    ScalarSettledFor z v g (X.clip a ma) :=
  fun i h => (x.soft i h).clip a ma

theorem shift (x : ScalarSettledFor z v g X) (a ma) :
    ScalarSettledFor z v g (X.shift a ma) :=
  fun i h => (x.soft i h).shift a ma

theorem scale (x : ScalarSettledFor z v g X) {a ma} (m : g.Mod a) :
    ScalarSettledFor z v g (X.scale a ma) :=
  fun i h => (x.soft i h).scale m

theorem seg (x : ScalarSettledFor z v g X) (y : ScalarSettledFor z v g Y) (t) :
    ScalarSettledFor z v g (X.seg Y t) :=
  fun i h => (x.soft i h).seg (y.soft i h) t

end ScalarSettledFor

namespace SettledFor

theorem weaken (x : SettledFor z P v g X) {h : Scale} (e : h ≤ g) :
    SettledFor z P v h X :=
  ⟨x.pieced.weaken e,x.scalar.weaken e⟩

theorem of_cut (x : X.Fits g) (e : ∀ t, StableFor z P v g (X.cut t)) :
    SettledFor z P v g X :=
  ⟨.of_cut x (fun t => (e t).split), .of_cut x (fun t => (e t).scalar)⟩

theorem const (a ma) :
    SettledFor z P v g (V.const a ma) :=
  ⟨.const _ _, .const _ _⟩

theorem zero :
    SettledFor z P v g 0 :=
  ⟨.zero,.zero⟩

theorem congr (x : SettledFor z P v g X) (d : g.Tiny (X.d₁ Y).val) :
    SettledFor z P v g Y :=
  ⟨x.pieced.congr d,x.scalar.congr d⟩

theorem sup (x : SettledFor z P v g X) (y : SettledFor z P v g Y) :
    SettledFor z P v g (X ⊔ Y) :=
  ⟨x.pieced.sup y.pieced, x.scalar.sup y.scalar⟩

theorem inf (x : SettledFor z P v g X) (y : SettledFor z P v g Y) :
    SettledFor z P v g (X ⊓ Y) :=
  ⟨x.pieced.inf y.pieced, x.scalar.inf y.scalar⟩

theorem add (x : SettledFor z P v g X) (y : SettledFor z P v g Y) :
    SettledFor z P v g (X + Y) :=
  ⟨x.pieced.add y.pieced, x.scalar.add y.scalar⟩

theorem clip (x : SettledFor z P v g X) (a ma) :
    SettledFor z P v g (X.clip a ma) :=
  ⟨x.pieced.clip a ma, x.scalar.clip a ma⟩

theorem shift (x : SettledFor z P v g X) (a ma) :
    SettledFor z P v g (X.shift a ma) :=
  ⟨x.pieced.shift a ma, x.scalar.shift a ma⟩

theorem scale (x : SettledFor z P v g X) {a ma} (m : g.Mod a) :
    SettledFor z P v g (X.scale a ma) :=
  ⟨x.pieced.scale m, x.scalar.scale m⟩

theorem seg (x : SettledFor z P v g X) (y : SettledFor z P v g Y) (t) :
    SettledFor z P v g (X.seg Y t) :=
  ⟨x.pieced.seg y.pieced t, x.scalar.seg y.scalar t⟩

end SettledFor

end OAI.NumberTheory.RankCircuits.Square
