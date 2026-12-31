module

public import OAI.NumberTheory.Langlands.LatticeModifications.Vendor.Pin
public import OAI.NumberTheory.Langlands.LatticeModifications.Vendor.Bridge.Mount
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Crossings along a bridge
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Vendor.Bridge

open scoped Ac
open Filter

variable {I : Type} {U : UFrame I} [Serre.Available.{0}] (l : Bridge U)

abbrev p := l.A.port l.v
abbrev bc : TFun l.S l.R.d.center := centered l.b l.R.d
abbrev Seq := ∀ i, (l.R.B i).N

def OK (X' : l.Seq) : Prop := ∃ c, ∀ᶠ i in U.f, (l.R.B i).rank (X' i) ≤ c

structure Cross (X : l.B.N) (X' : l.Seq) where
  ok : l.OK X'
  root : l.S
  left : Pin l.a X root
  right : Pin l.bc (l.R.d.toCenter ⟨X', ok⟩) root

def home (s : l.S) : l.Cross (l.a s) (l.b s).1 :=
  ⟨(l.b s).2, s, Pin.home _ _, Pin.home _ _⟩

def unit : l.Cross (tUnit l.B.N) (tUnit l.R.W).1 :=
  ⟨(tUnit l.R.W).2, tUnit l.S, Pin.unit _, Pin.unit _⟩

variable {l} (M : l.Mount) {X Y Z : l.B.N} {X' Y' Z' : l.Seq}
  (x : l.Cross X X') (y : l.Cross Y Y') (z : l.Cross Z Z')

namespace Cross

def thread : l.R.W := ⟨X', x.ok⟩

def tensor : l.Cross (X ⊗ₒ Y) (fun i => X' i ⊗ₒ Y' i) :=
  ⟨(x.thread ⊗ₒ y.thread).2, x.root ⊗ₒ y.root,
    x.left.tensor y.left, x.right.tensor y.right⟩

/-- Conjugation on either side, from evaluated wires to evaluated roots. -/
def L (f : Mor (l.e.eval X) (l.e.eval Y)) : Mor (l.F x.root) (l.F y.root) :=
  x.left.atRoot y.left l.e.eval f

def R (f : Mor (l.R.eval x.thread) (l.R.eval y.thread)) :
    Mor (l.G x.root) (l.G y.root) :=
  x.right.atRoot y.right l.R.d.out f

lemma inj : Function.Injective (x.R y) :=
  Pin.injective x.right y.right l.R.d.out

end Cross

namespace Mount

def clasp (M : l.Mount) (x : l.Cross X X') :
    Heart.Clasp M.E (l.e.eval X) (fun i => (l.R.e i).eval (X' i)) where
  ok := l.R.batch.ok x.thread
  iso := (M.E.iso (l.e.eval.iso x.left.iso)).trans
    ((M.iso.app x.root).trans (l.R.d.out.iso x.right.iso).symm)

def lift (M : l.Mount) (x : l.Cross X X') (y : l.Cross Y Y')
    (f : Mor (l.e.eval X) (l.e.eval Y)) :
    Mor (l.R.eval x.thread) (l.R.eval y.thread) :=
  (M.clasp x).lift (M.clasp y) f

omit [Serre.Available.{0}] in
private lemma cancel {C : Ac} {a b a' b' s t r p : C}
    (x : IsoA a' s) (y : IsoA b' t) (u : Mor s r) (v : Mor p t)
    (g : Mor r a) (h : Mor b p) (f : Mor a b) :
    x.inv ≫ₐ (((x.hom ≫ₐ u) ≫ₐ g) ≫ₐ f ≫ₐ (h ≫ₐ v ≫ₐ y.inv)) ≫ₐ y.hom =
      u ≫ₐ (g ≫ₐ f ≫ₐ h) ≫ₐ v := by
  simp [Mor.seq_assoc]

lemma key (f : Mor (l.e.eval X) (l.e.eval Y)) :
    x.R y (M.lift x y f) = l.m.map (x.L y f) := by
  rw [← M.map, Cross.L, Pin.atRoot, AF.map_seq, AF.map_seq]
  exact cancel (l.R.d.out.iso x.right.iso) (l.R.d.out.iso y.right.iso)
    (M.iso.app x.root).inv (M.iso.app y.root).hom (M.E.map (l.e.eval.map _))
    (M.E.map (l.e.eval.map _)) (M.E.map f)

lemma at_map (f : Mor (l.e.eval X) (l.e.eval Y))
    (g : Mor (l.R.eval x.thread) (l.R.eval y.thread))
    (u : Mor x.root y.root)
    (hf : x.L y f = l.F.map u) (hg : x.R y g = l.G.map u) :
    M.lift x y f = g := by
  apply x.inj y
  rw [key, hf, hg]
  exact l.m.map_map u

lemma lift_assoc :
    M.lift ((x.tensor y).tensor z) (x.tensor (y.tensor z))
      (l.e.eval.map (tAssoc X Y Z).hom) =
      l.R.eval.map (tAssoc x.thread y.thread z.thread).hom :=
  M.at_map _ _ _ _ (tAssoc x.root y.root z.root).hom
    (Pin.assoc x.left y.left z.left l.e.eval)
    (Pin.assoc x.right y.right z.right l.R.d.out)

lemma lift_braid :
    M.lift (x.tensor y) (y.tensor x) (l.e.eval.map (tBraid X Y).hom) =
      l.R.eval.map (tBraid x.thread y.thread).hom :=
  M.at_map _ _ _ _ (tBraid x.root y.root).hom
    (Pin.braid x.left y.left l.e.eval)
    (Pin.braid x.right y.right l.R.d.out)

lemma lift_lunit :
    M.lift (l.unit.tensor x) x (l.e.eval.map (tLUnit X).hom) =
      l.R.eval.map (tLUnit x.thread).hom :=
  M.at_map _ _ _ _ (tLUnit x.root).hom
    (Pin.lunit x.left l.e.eval) (Pin.lunit x.right l.R.d.out)

lemma lift_runit :
    M.lift (x.tensor l.unit) x (l.e.eval.map (tRUnit X).hom) =
      l.R.eval.map (tRUnit x.thread).hom :=
  M.at_map _ _ _ _ (tRUnit x.root).hom
    (Pin.runit x.left l.e.eval) (Pin.runit x.right l.R.d.out)

lemma lift_map {s t} (f : Mor s t) :
    M.lift (l.home s) (l.home t) (l.e.eval.map (l.a.map f)) = l.R.eval.map (l.b.map f) :=
  M.at_map _ _ _ _ f
    (@Pin.home_eq _ _ _ _ _ l.a s t l.e.eval (l.F.map f))
    (@Pin.home_eq _ _ _ _ _ l.bc s t l.R.d.out (l.G.map f))

lemma lift_mul (s t) :
    M.lift ((l.home s).tensor (l.home t)) (l.home (s ⊗ₒ t))
      (l.e.eval.map (l.a.mul s t).hom) = l.R.eval.map (l.b.mul s t).hom := by
  refine M.at_map _ _ _ _ (aid (s ⊗ₒ t)) ?_ ?_ <;> erw [AF.map_aid]
  · exact @Pin.home_mul _ _ _ _ _ l.a s t l.e.eval
  · exact @Pin.home_mul _ _ _ _ _ l.bc s t l.R.d.out

lemma lift_unit :
    M.lift l.unit (l.home (tUnit l.S)) (l.e.eval.map l.a.unit.hom) =
      l.R.eval.map l.b.unit.hom := by
  refine M.at_map _ _ _ _ (aid (tUnit l.S)) ?_ ?_ <;> erw [AF.map_aid]
  · exact @Pin.home_unit _ _ _ _ _ l.a l.e.eval
  · exact @Pin.home_unit _ _ _ _ _ l.bc l.R.d.out

omit [Serre.Available.{0}] in
private lemma pullWr {S N C : Ac.{0}} [Tensor S] [Tensor N] [Abel C] [Measured C]
    {F : AF N C} (p : Porthole F) (g : TFun S N) {a b : S}
    (f : Mor (F (g a)) (F (g b))) (c : S) :
    F.map (g.mul a c).inv ≫ₐ p.active.wr f (g c) ≫ₐ F.map (g.mul b c).hom =
      (p.pull g).active.wr f c := by
  rw [p.pull_wr, ← Mor.seq_assoc, ← F.map_seq, IsoA.inv_hom, F.map_aid, Mor.aid_seq]

lemma lift_wr (f : Mor (l.e.eval X) (l.e.eval Y)) :
    M.lift (x.tensor z) (y.tensor z) (l.p.active.wr f Z) =
      l.R.port.active.wr (M.lift x y f) z.thread := by
  have left : (x.tensor z).L (y.tensor z) (l.p.active.wr f Z) =
      (l.p.pull l.a).active.wr (x.L y f) z.root :=
    (x.left.wr y.left z.left _ l.p.active f).trans (pullWr l.p l.a (x.L y f) z.root)
  have right (t : Mor (l.R.eval x.thread) (l.R.eval y.thread)) :
      (x.tensor z).R (y.tensor z) (l.R.port.active.wr t z.thread) =
      (l.R.port.pull l.b).active.wr (x.R y t) z.root :=
    (x.right.wr y.right z.right _ l.R.d.outer t).trans
      (pullWr l.R.port l.b (x.R y t) z.root)
  apply (x.tensor z).inj (y.tensor z)
  erw [right, key, key, left]
  exact l.m.map_wr _ _

lemma lift_seq (f : Mor (l.e.eval X) (l.e.eval Y)) (g : Mor (l.e.eval Y) (l.e.eval Z)) :
    M.lift x z (f ≫ₐ g) = M.lift x y f ≫ₐ M.lift y z g :=
  (M.clasp x).lift_seq (M.clasp y) _ f g

lemma lift_wl (f : Mor (l.e.eval X) (l.e.eval Y)) :
    M.lift (z.tensor x) (z.tensor y) (l.p.active.wl Z f) =
      l.R.port.active.wl z.thread (M.lift x y f) := by
  rw [Active.wl, Active.wl, tBraid_inv, tBraid_inv, M.lift_seq _ (x.tensor z),
    M.lift_seq _ (y.tensor z), M.lift_braid, M.lift_braid, M.lift_wr]
  rfl

lemma clasp_home (s : l.S) :
    (M.clasp (l.home s)).iso.hom = (M.iso.app s).hom := by
  change M.E.map (l.e.eval.map (aid _)) ≫ₐ _ ≫ₐ l.R.d.out.map (aid _) = _
  erw [AF.map_aid, AF.map_aid, AF.map_aid, Mor.seq_aid, Mor.aid_seq]
  rfl

end Mount
end OAI.NumberTheory.Langlands.LatticeModifications.Vendor.Bridge
