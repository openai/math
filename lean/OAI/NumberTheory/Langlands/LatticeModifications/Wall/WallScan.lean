module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reed
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Valid

/-!
# Scans: readings without surjectivity

For example the envelope allows highlighting up to one mark from a finite
branch; the allowed label set could highlight this mark only on a subset
of the base, or not at all.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG _root_.CategoryTheory Shape MulOpposite

variable {R : Roster} {S : Shape R} {A B : R.Alg}

namespace Reed
variable {r s t : Reed S}

namespace Map

def refl (r : Reed S) : Map r r :=
  ⟨𝟙 _,r.act.equivariant_id,fun _ => (S.forget_refl _).symm⟩

def trans (f : Map r s) (g : Map s t) : Map r t :=
  ⟨f.f ≫ g.f, f.eqv.trans g.eqv,fun _ => by
    rw [Space.comp_app, g.base, f.base]; exact S.forget_forget ..⟩


def down (r : Reed S) : Map r.layer.reed r :=
  ⟨r.openDry,r.openDry_equivariant,
    fun x => (r.dry_over x).trans (S.forget_refl _).symm⟩

end Map

end Reed

def Layer.Map.reed {O P : Layer S} (m : O.Map P) : O.reed.Map P.reed :=
  ⟨m.sp,m.sp_equivariant,fun x => m.base x.1⟩

structure Scan (D : Setting R) (r : Reed S) where
  pick {A : R.Alg} [PerfectRing A R.p] : Inspector S A → D.Stone → r.Y A
  base {A : R.Alg} [PerfectRing A R.p] (x : Inspector S A) d :
    r.base.app (pick x d) = (S.forget le_top).app x.x
  map {A B : R.Alg} [PerfectRing A R.p] [PerfectRing B R.p]
    (f : A ⟶ B) (x : Inspector S A) d :
    r.Y.map f (pick x d) = pick (x.map f) d
  reframe {A : R.Alg} [PerfectRing A R.p]
    (x : Inspector S A) d (a : S.Actor ⊤ A) (ha : a.Fits 0) :
    r.act.act (Actor.lower le_top a) (pick x d) (ha.lower _) =
      pick (ha.actInspector x) d
  shift {A : R.Alg} [PerfectRing A R.p] (x : Inspector S A) d (j : R.JAll) :
    pick (j • x) d = pick x (op j • d)
  lc {A : R.Alg} [PerfectRing A R.p] (x : Inspector S A) (y : r.Y A) :
    IsOpen {d | pick x d = y}

variable {D : Setting R} {O : Layer S}


def Reading.scan (p : Reading D O) : Scan D O.reed :=
  ⟨p.pick,p.base,p.map,p.reframe,p.shift,p.lc⟩

namespace Reed.Map

variable {r s t : Reed S}

def Reads (f : Map r s) (p : Scan D r) (q : Scan D s) : Prop :=
  ∀ ⦃A : R.Alg⦄ [PerfectRing A R.p] (x : Inspector S A) d,
    f.f.app (p.pick x d) = q.pick x d

lemma Reads.trans {f : Map r s} {g : Map s t} {p : Scan D r} {q : Scan D s} {v : Scan D t}
    (h : f.Reads p q) (k : g.Reads q v) : (f.trans g).Reads p v :=
  fun _ _ x d => (congrArg g.f.app (h x d)).trans (k x d)

def push (f : Map r s) (p : Scan D r) : Scan D s where
  pick x d := f.f.app (p.pick x d)
  base _ _ := by rw [f.base, p.base]; exact S.forget_forget ..
  map _ _ _ := by rw [← f.f.naturality,p.map]
  reframe x d a ha := by
    erw [← p.reframe,f.eqv.action]
    exact s.act.act_congr (Actor.lower_lower ..).symm rfl
  shift _ _ _ := by rw [p.shift]
  lc x _ := isOpen_iff_forall_mem_open.mpr fun _ h =>
    ⟨_,fun _ e => (congrArg f.f.app e).trans h,p.lc x _,rfl⟩

end Reed.Map

def Screen.Sees (X : Screen D S) {r : Reed S} (p : Scan D r) : Prop :=
  ∃ f : X.toLayer.reed.Map r, f.Reads X.reading.scan p


structure Reed.Valid (r : Reed S) : Prop where
  chart : Charted r.Y
  etale ⦃U : Space R.k⦄ ⦃u : U ⟶ r.Y⦄ : PQPChart u → Etale (u ≫ r.base)

class ScanAPI (R : Roster) : Prop where
  sp {S : Shape R} {O : Layer S} : O.Valid → O.reed.Valid
  layer {S : Shape R} {r : Reed S} : r.Valid → r.layer.Valid
  recover {S : Shape R} {O : Layer S} :
    O.Valid → IsIso ((Reed.Map.refl O.reed).total 1).map
  realize {S : Shape R} {D : Setting R} {r : Reed S} (p : Scan D r) :
    r.Valid → ∃ X : Screen D S, X.Valid ∧ X.Sees p
  unique {S : Shape R} {D : Setting R} {X : Screen D S} {r : Reed S}
    (hx : X.Valid) (hr : r.Valid) {f g : X.toLayer.reed.Map r} {p : Scan D r} :
    f.Reads X.reading.scan p → g.Reads X.reading.scan p → f = g

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
