module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Refine

/-! # Forgetting observations -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Layer
open AG CategoryTheory Space

variable {R : Roster} {S : Shape R} {l : ℕ} (O : Layer S)

def forgetPlain (h : l ≤ O.level) : O.Map (plain S l) where
  e := 1
  le := ENat.natCast_le_natCast.mpr h
  map := prod.lift O.t (O.base ≫ S.forget (ENat.natCast_le_natCast.mpr h))
  t _ := (R.ram_one _).symm
  base _ := rfl
  lift _ _ _ _ _ := Prod.ext (O.t_lift ..)
    ((congrArg _ (O.base_lift ..)).trans (Shape.Actor.Fits.forget_act ..))

variable {O} {P : Layer S}

lemma Map.eq_plain {f g : O.Map (plain S l)} (h : f.e = g.e) : f = g := by
  refine ext h ?_
  ext A x : 2
  exact Prod.ext ((f.t x).trans (by rw [h]; exact (g.t x).symm))
    ((f.base x).trans (g.base x).symm)

lemma Map.trans_forgetPlain (a : P.Map O) (e : a.e = 1) (h : l ≤ O.level) :
    a.trans (O.forgetPlain h) = P.forgetPlain (h.trans (ENat.natCast_le_natCast.mp a.le)) :=
  Map.eq_plain (by rw [Map.trans_e,e,one_mul]; rfl)

lemma inj_spBase {A : R.Alg} :
    Function.Injective ((plain S l).spBase.app (A:=A)) :=
  fun x y eq => Subtype.ext (Prod.ext (x.2.trans y.2.symm) eq)

instance : IsIso (plain S l).spBase :=
  (Space.isIso_iff_bijective _).mpr fun A => ⟨inj_spBase, fun x =>
    ⟨⟨((0 : R.Coord A),x),rfl⟩,rfl⟩⟩

lemma Map.reads_plain (f : O.Map (plain S l)) {D : Setting R}
    (r : Reading D O) (s : Reading D (plain S l)) : f.Reads r s := by
  intro A _ x d
  apply inj_spBase
  rw [s.base]
  refine (f.base _).trans ?_
  exact (congrArg _ (r.base x d)).trans (S.forget_forget ..)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Layer
