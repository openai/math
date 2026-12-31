module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Stem.Lining
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.TranslateWindow

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity

namespace Stem
open ArithmeticIntersections Arith OrderDual
open scoped Ac

variable {E : Base} {R : Arith}

/-- The local half of the dictionary across Mirror. -/
structure Windows (r : Reversal E.R R) (P : PrimePlaces R) where
  send {A X} (m : Mirror r A X) (p : Nat.Primes) (u v : ℝ) :
    Sb (E.P.reduce p u v A.obj) ≃o (Sb (P.reduce p (-v) (-u) X.obj))ᵒᵈ
  length {A X} (m : Mirror r A X) p u v a : rk (send m p u v a) = rk a
  spec {A X} (m : Mirror r A X) p u v a :
    (send m p u v (E.P.sp p u v A a)).ofDual = P.sp p (-v) (-u) X (m.cut a).ofDual
  slide {A X} (m : Mirror r A X) p {u v s t} (h : u ≤ s) (h' : v ≤ t) (a) :
    (send m p s t (((E.P.place p).slide u v s t _).push a)).ofDual =
      ((P.place p).slide (-t) (-s) (-v) (-u) _).pull (send m p u v a).ofDual
  push {A B X Y} {m : Mirror r A X} {n : Mirror r B Y} {f g} (h : m.Agrees n f g) p u v a :
    (send n p u v (((E.P.reduce p u v).map f).push a)).ofDual =
      ((P.reduce p (-v) (-u)).map g).pull (send m p u v a).ofDual

variable {r : Reversal E.R R}

namespace Windows

variable {P : PrimePlaces R} (W : Windows r P) {A B : E.R.Bundle} {X Y : R.Bundle}

theorem kernel {m : Mirror r A X} {n : Mirror r B Y} {f g} (h : m.Agrees n f g) (p u v) :
    (W.send m p u v).symm (toDual (((P.reduce p (-v) (-u)).map g).push ⊤)) =
      ((E.P.reduce p u v).map f).pull ⊥ := by
  refine eq_of_forall_le_iff fun a => ?_
  rw [← Mor.push_le_iff, ← (W.send n p u v).le_iff_le (y := ⊥), map_bot,
    ← (W.send m p u v).le_iff_le (x := a), OrderIso.apply_symm_apply]
  change (((P.reduce p (-v) (-u)).map g).push ⊤ ≤ (W.send m p u v a).ofDual) ↔
    ⊤ ≤ (W.send n p u v _).ofDual
  rw [Mor.push_le_iff, W.push h]

theorem same (m : Mirror r A X) (p) {u v s t} (h : width u v = width s t) (x : Sb X.obj) :
    ∃ y : Sb A.obj,
      (W.send m p u v).symm (toDual ((P.reduce p (-v) (-u)).sub x)) =
        (E.P.reduce p u v).sub y ∧
      (W.send m p s t).symm (toDual ((P.reduce p (-t) (-s)).sub x)) =
        (E.P.reduce p s t).sub y := by
  let n := Mirror.bounce r (Bundle.of x.obj)
  let f := m.lift n x.incl
  have read (i j : ℝ) : (W.send m p i j).symm (toDual ((P.reduce p (-j) (-i)).sub x)) =
      (((E.P.place p).reduce i j).map f).pull ⊥ := by
    have k := W.kernel (m.agrees_lift n x.incl) p i j
    rw [Mor.push_top] at k
    exact k
  obtain ⟨y,hy⟩ := (E.P.place p).reduce_surjective u v A.obj
    ((((E.P.place p).reduce u v).map f).pull ⊥)
  refine ⟨y, (read u v).trans hy.symm, (read s t).trans ?_⟩
  have e := congrArg ((E.P.place p).translate h _) hy
  rw [Place.translate_sub, Place.translate_pull, map_bot] at e
  exact e.symm

end Windows

variable {K : Sky} {S : Static} {k : Seat R K} {b : MountOp S R}

theorem Windows.spools (W : Windows r k.P)
    (C : ∀ A, Carried E r k (b.r.tile A)) :
    ∃ Q : Spools k b E, Q.Valid := by
  let Q : Spools k b E :=
    ⟨fun A => (C A).spin, fun A w => (C A).dry w,
      fun A w p u v => (W.send ((C A).m w) p u v).symm,
      fun A v w => ((C A).m v).lift ((C A).m w)⟩
  refine ⟨Q, ?_⟩
  constructor
  · exact fun A => (C A).valid
  · exact fun A {_} _ => ((C A).dry _).bijective
  · exact fun A {_} _ _ _ => ((C A).dry _).le_iff_le
  · exact fun A {_} _ => (C A).dry_rk _
  · exact fun A {_} => (C A).dry_ht
  · exact fun A {_} => (C A).dry_slot
  · exact fun A {_} _ _ _ _ => (W.send ((C A).m _) _ _ _).symm.bijective
  · exact fun A {_} _ _ _ _ _ _ => (W.send ((C A).m _) _ _ _).symm.le_iff_le
  · intro A w _ p u v x
    set m := (C A).m w
    change rk ((W.send m p u v).symm x) = _
    rw [← W.length m p u v, OrderIso.apply_symm_apply]
  · intro A w _ p u v x
    let m := (C A).m w
    change (W.send m p u v).symm _ = E.P.sp _ _ _ _ (m.cut.symm _)
    apply (W.send m p u v).injective
    rw [OrderIso.apply_symm_apply]
    symm
    apply ofDual.injective
    rw [W.spec, OrderIso.apply_symm_apply]
    rfl
  · intro A w _ p u v s t h h' x
    let m := (C A).m w
    apply (W.send m p s t).injective
    change W.send m p s t ((W.send m p s t).symm _) =
      W.send m p s t (((E.P.place p).slide _ _ _ _ _).push ((W.send m p u v).symm x))
    apply ofDual.injective
    rw [W.slide m p h h', OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]
    rfl
  · exact fun A {_} _ => W.same ((C A).m _)
  · exact fun A _ => ((C A).m _).lift_id
  · exact fun A _ _ _ _ _ =>
      Mirror.lift_seq ((C A).m _) ((C A).m _) ((C A).m _) _ _
  · exact fun A {_ _} hv h p => ((C A).agrees p hv h).lift
  · exact fun A => (C A).dry_lift
  · intro A i j g p u v x
    let m := (C A).m i
    let n := (C A).m j
    change (W.send n p u v).symm _ =
      ((E.P.reduce _ _ _).map (m.lift n _)).push ((W.send m p u v).symm _)
    apply (W.send n p u v).injective
    apply ofDual.injective
    rw [W.push (m.agrees_lift n _), OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]
    rfl

theorem Seated.spools [Mixed.Avg.HubAPI] [NeutralTensor E.R]
    (L : Seated E r k) (hE : Mixed.Palettes.Ready E.pal Set.univ)
    (W : Windows r k.P) (b : MountOp S R) :
    ∃ Q : Spools k b E, Q.Valid :=
  W.spools (L.carry hE b)

end Stem
end OAI.NumberTheory.Langlands.GaloisReciprocity
