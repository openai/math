module
public import OAI.NumberTheory.Langlands.LatticeModifications.Raw
public import OAI.NumberTheory.Langlands.LatticeModifications.BenchDefs

/-!
Eye transport for graded carriers
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye

open scoped Ac

variable {B : Bench} {H : Heart} (e : B.Eye H)
  {G : Type} [AddCommGroup G] {R : Graded B.N G}
  {X Y Z : B.N} {g h k : G}

def Carries (f : Car R B.A g X Y) (u : Car R e.active g X Y) :=
  e.map f.arr = u.arr

namespace Carries

variable {e} {f : Car R B.A g X Y} {u : Car R e.active g X Y}

lemma regrade (a : e.Carries f u) (d : g = h) :
    e.Carries (f.regrade d) (u.regrade d) := by subst d; exact a

lemma pure (R : Graded B.N G) {x : B.Arr X Y} {y} (a : e.map x = y) :
    e.Carries (Car.pure R _ x) (Car.pure _ _ y) :=
  (e.map_seq _ _).trans (congrArg (· ≫ₐ _) a)

lemma act (a : e.Carries f u) (d : h + g = k) : e.map (f.act d) = u.act d := by
  unfold Car.act
  rw [map_seq, map_wr, map_passive, a]

lemma thenTo {s : Car R B.A h Y Z} {v} (a : e.Carries f u) (b : e.Carries s v)
    (d : g + h = k) :
    e.Carries (f.thenTo s d) (u.thenTo v d) :=
  (e.map_seq _ _).trans (congrArg₂ (· ≫ₐ ·) a (b.act d))


lemma whiskL (a : e.Carries f u) (Z) : e.Carries (f.whiskL Z) (u.whiskL Z) := by
  change e.map (_ ≫ₐ _) = _
  rw [map_seq, map_wl, map_passive, a]
  rfl

lemma whiskR (a : e.Carries f u) (Z) : e.Carries (f.whiskR Z) (u.whiskR Z) := by
  change e.map (_ ≫ₐ _ ≫ₐ _) = _
  rw [map_seq, map_seq, map_passive, map_passive, a.whiskL Z]
  rfl

variable {x y z : Atom B.N G}

lemma ofEq (R : Graded B.N G) (d : x.g = y.g) {m : B.Arr x.aux y.aux} {n}
    (a : e.map m = n) :
    e.Carries (Ent.ofEq R B.A d m) (Ent.ofEq R e.active d n) :=
  (pure R a).regrade _

lemma id (e : B.Eye H) (R : Graded B.N G) (x) :
    e.Carries (Ent.id R B.A x) (Ent.id R e.active x) :=
  ofEq R _ (e.map_aid _)

variable {m : Ent R B.A x y} {n : Ent R e.active x y}

lemma seq {s : Ent R B.A y z} {t : Ent R e.active y z}
    (a : e.Carries m n) (b : e.Carries s t) :
    e.Carries (m.seq s) (n.seq t) :=
  a.thenTo b _

lemma eval (a : e.Carries m n) : e.map m.eval = n.eval :=
  a.act _

lemma wl (a : e.Carries m n) (z) : e.Carries (m.wl z) (n.wl z) :=
  (a.whiskL _).regrade _

lemma wr (a : e.Carries m n) (z) : e.Carries (m.wr z) (n.wr z) :=
  (a.whiskR _).regrade _

end Carries
end OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye
