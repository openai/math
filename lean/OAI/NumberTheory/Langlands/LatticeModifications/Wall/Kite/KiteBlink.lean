module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.KiteDisplay
public import OAI.NumberTheory.Langlands.AG.CanopySlip

/-! # Transmitting across kite edges -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open _root_.CategoryTheory AG Space QC Wing
variable {R : Roster} {S : Shape R} {T : Trait S} {n : ℕ+} {l : ℕ}
    {ι : Type} [Finite ι]

namespace Kite

variable {K : Kite S ι l} {A : R.Alg}

def Blink (K : Kite S ι l) (T : Trait S) [Fintype ι] : Prop :=
  ∃ τ : (unit (Layer.plain S l).space).Sec, τ.pull (S.olive l) = 0 ∧
  ∀ i, ∃ b : ι → (unit (air T l).arr).Sec,
    ∀ ⦃A : R.Alg⦄ [PerfectRing A R.p] (a : (air T l).arr A) (r : A),
      let x := (air T l).src.app a
      let y := (air T l).tgt.app a
      K.F.w.ideal.val x = Ideal.span {r} →
      (τ.eval x : A) * r ∣ ((K.F.w.x (some i)).eval y : A) -
        ∑ j, ((b j).eval a : A) * (K.F.w.x (some j)).eval x

namespace Cargo.BeamKit
variable {u : K.Cargo T n} (b : u.BeamKit)
  (g : K.Good T n) (c : u.e.Cover)

omit [Finite ι] in
lemma note (a : u.M.special.gd.arr A) :
    (u.M.gdSp.trans u.M.gdMap).arr.app a =
      (S.olive_equivariant l T).map.arr.app (u.M.special.baseMap.arr.app a) :=
  Reframe.Arrow.ext (congrArg (·.app a.src) u.M.plain_olive) rfl

lemma stamp_olive (a : (S.gd l).arr A) :
    (air T l).src.app ((S.olive_equivariant l T).map.arr.app a) =
      (S.olive l).app ((S.gd l).src.app a) := rfl


variable [CartierAPI] [ChartedAPI R.k]

include g c

set_option backward.isDefEq.respectTransparency.types false in
lemma north {x y : u.M.special.space A} {a} (e : u.M.special.gd.Edge a x y) v :
    b.sp.north.app y (u.cloak.coverCharge.beam.act e v) =
      b.sp.north.app x v := by
  refine b.d.north_act R.p c ?_ (e.push u.M.gdSp) v
  rw [b.cost, show K.F.w.x none = _ from g.clip]
  refine Sec.ext fun _ z => ?_
  have h := u.M.gdMap.tgt z
  simp only [Sec.eval_pull]
  rw [← h]
  rfl


omit g in
lemma spin [Fintype ι] (h : K.Blink T) (i : ι) :
    ∃ r : ι → (unit (air T l).arr).Sec,
    ∀ ⦃A⦄ {x y : u.M.special.space A} {a} (e : u.M.special.gd.Edge a x y) v,
      b.sp.east.app y (u.cloak.coverCharge.beam.act e v) i =
      ∑ j, ((r j).eval ((u.M.gdSp.trans u.M.gdMap).arr.app a) : A) * b.sp.east.app x v j := by
  obtain ⟨τ,z,k⟩ := h
  obtain ⟨r,k⟩ := k i
  let hax := u.M.gdMap.arr
  refine ⟨r,?_⟩
  intro A x y a e v
  refine b.d.east_act R.p c ((τ.pull (air T l).src).pull hax) i
    (fun j => (r j).pull hax) ?_ (e.push u.M.gdSp) ?_ v
  · intro B _ g d hd
    simp_rw [b.cost]
    rw [u.ideal] at hd
    have q := k (hax.app g) d hd
    have e := u.M.gdMap.tgt g
    change (air T l).tgt.app (hax.app g) = _ at e
    dsimp only at q
    rw [e] at q
    exact q
  · change τ.eval ((air T l).src.app ((u.M.gdSp.trans u.M.gdMap).arr.app a)) = _
    erw [note,stamp_olive]
    exact congrArg (·.eval ((S.gd l).src.app (u.M.special.baseMap.arr.app a))) z


omit g c in
lemma signal [Fintype ι] [Nonempty ι] [StampAPI] (u : K.Cargo T n)
    (g : K.Good T n) (c : u.e.Cover) (h : K.Blink T) :
    Nonempty (Cloak.Signal u.hinge K.chord) := by
  obtain ⟨b⟩ := available u
  refine ⟨b.display g,fun _ => b.north g c,?_⟩
  intro A x y z t a a' e e' hm v w hv
  funext i
  obtain ⟨r,eq⟩ := b.spin c h i
  change b.sp.east.app x v = b.sp.east.app z w at hv
  refine (eq e v).trans (Eq.trans ?_ (eq e' w).symm)
  rw [note a,hm,← note,hv]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Kite.Cargo.BeamKit
