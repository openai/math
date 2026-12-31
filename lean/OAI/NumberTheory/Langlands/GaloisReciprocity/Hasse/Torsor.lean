module

public import OAI.NumberTheory.Langlands.AG.Smooth
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.DiagonalTheory
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var.GlobalBase
public import OAI.NumberTheory.Langlands.FRep.ScalarBasic
public import OAI.NumberTheory.Langlands.AG.Finite
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Finite coefficient systems by torsor presentations

For the zeta corollary we will need to deal with two different
presentations (the extension to a good-reduction model can use a
different torsor). We define identification by descent data:
invertible, locally constant, transition-compatible maps.
Torsor condition on geometric fibers.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse
open _root_.CategoryTheory AlgebraicGeometry.Langlands.EtaleTheory AG Space


variable {X : Space ℤ} {G H : Type} [Group G] [Group H]


/-- Torsor condition on fibers. -/
structure FiberLaw {Y : Space ℤ} (π : Y ⟶ X) (r : G → (Y ⟶ Y)) : Prop where
  lift {K : Type} [Field K] [IsAlgClosed K] (x : spec K ⟶ X) :
    ∃ y, y ≫ π = x
  transport {K : Type} [Field K] [IsAlgClosed K] (y z : spec K ⟶ Y) :
    y ≫ π = z ≫ π → ∃! g, y ≫ r g = z

omit [Group G] in
lemma FiberLaw.base {Y Z W : Space ℤ} {π : Y ⟶ X} {f : Z ⟶ X} {q : W ⟶ Z} {p : W ⟶ Y}
    {r : G → (Y ⟶ Y)} (l : FiberLaw π r)
    (sq : IsPullback p q π f)
    (s : G → (W ⟶ W)) (hp : ∀ g, s g ≫ p = p ≫ r g)
    (hq : ∀ g, s g ≫ q = q) : FiberLaw q s where
  lift x := by
    obtain ⟨y,e⟩ := l.lift (x ≫ f)
    exact ⟨_, sq.lift_snd y x e⟩
  transport y z h := by
    obtain ⟨g,e,u⟩ := l.transport (y ≫ p) (z ≫ p) (by
      rw [Category.assoc, Category.assoc, sq.w, ← Category.assoc, h, Category.assoc])
    refine ⟨g, sq.hom_ext ?_ ?_, fun a ha => u a ?_⟩
    · rw [Category.assoc, hp, ← Category.assoc]; exact e
    · rw [Category.assoc, hq, h]
    · change (_ ≫ p) ≫ _ = _
      rw [Category.assoc, ← hp, ← Category.assoc, ha]


structure TorsorCover (G : Type) [Group G] (X : Space ℤ) where
  Y : Space ℤ
  π : Y ⟶ X
  etale : Etale π
  finite : FiniteMap π
  right : G → (Y ⟶ Y)
  one : right 1 = 𝟙 Y
  mul : ∀ g h, right (g * h) = right g ≫ right h
  over : ∀ g, right g ≫ π = π
  fibers : FiberLaw π right

namespace TorsorCover

variable (T : TorsorCover G X)

def pull {Z : Space ℤ} (f : Z ⟶ X) : TorsorCover G Z where
  Y := pb T.π f
  π := pb.snd _ _
  etale := T.etale.pb_snd f
  finite := T.finite.pb_snd f
  right g := pb.lift (pb.fst .. ≫ T.right g) (pb.snd ..)
    (by rw [Category.assoc, T.over, pb.condition])
  one := pb.hom_ext
    (show pb.fst .. ≫ T.right 1 = pb.fst .. from by rw [T.one, Category.comp_id])
    rfl
  mul g h := pb.hom_ext
    (show pb.fst .. ≫ T.right (g*h) = pb.fst .. ≫ T.right g ≫ T.right h from by rw [T.mul])
    rfl
  over _ := rfl
  fibers := T.fibers.base (pb.isPullback ..) _ (fun _ => rfl) (fun _ => rfl)


abbrev pairSpace (S : TorsorCover H X) := pb T.π S.π

def pairRight (S : TorsorCover H X) (g : G × H) :
    T.pairSpace S ⟶ T.pairSpace S :=
  pb.lift (pb.fst .. ≫ T.right g.1) (pb.snd .. ≫ S.right g.2)
    (by rw [Category.assoc, Category.assoc, T.over, S.over, pb.condition])

/-- Equality of the two coefficient systems, by descent. -/
def Identify (S : TorsorCover H X) {E : Type} [Field E] (U : FRep E G) (V : FRep E H) :
    Prop :=
  ∃ e : (T.pairSpace S).Pt → U ≃ₗ[E] V, IsLocallyConstant e ∧
    ∀ g y u, e y (U.ρ g.1 u) = V.ρ g.2 (e (ptMap (T.pairRight S g) y) u)

end TorsorCover

structure Datum (R E : Type) [CommRing R] [Field E] where
  X : Var R
  G : Type
  [group : Group G]
  [finite : Fintype G]
  T : TorsorCover G X.obj.left
  U : FRep E G

attribute [instance] Datum.group Datum.finite

variable {R R' E E' : Type} [CommRing R] [CommRing R'] [Field E] [Field E']

namespace Datum

variable (P : Datum R E)

/-- Torsor space viewed as a smooth proper variety. -/
def total : Var R where
  obj := Over.mk (P.T.π ≫ P.X.obj.hom)
  smooth := P.T.etale.smooth.comp P.X.smooth
  proper := P.T.finite.proper.comp P.X.proper

def right (g : P.G) : P.total.obj ⟶ P.total.obj :=
  Over.homMk (P.T.right g) (by
    change P.T.right g ≫ P.T.π ≫ P.X.obj.hom = _
    rw [← Category.assoc, P.T.over]
    rfl)


lemma right_one : P.right 1 = 𝟙 _ := Over.OverMorphism.ext P.T.one
lemma right_mul (g h : P.G) : P.right (g*h) = P.right g ≫ P.right h :=
  Over.OverMorphism.ext (P.T.mul g h)

def map (σ : E →+* E') : Datum R E' :=
  { P with U := P.U.map σ }

def pull {Z : Var R'} (f : Z.obj.left ⟶ P.X.obj.left) : Datum R' E :=
  { P with X := Z, T := P.T.pull f }

def restrict {Z : Var R} (f : Z.obj ⟶ P.X.obj) : Datum R E := P.pull f.left

def change (f : R →+* R') : Datum R' E := P.pull (P.X.changeOver f).top

def baseOver (f : R →+* R') : P.total.BaseOver f (P.change f).total where
  top := pb.fst P.T.π (P.X.changeOver f).top
  sq := (pb.isPullback P.T.π _).paste_vert (P.X.changeOver f).sq

lemma right_change (f : R →+* R') (g : P.G) :
    (P.change f).right g = (P.baseOver f).lift (P.right g) := by
  apply Over.OverMorphism.ext
  apply (P.baseOver f).sq.hom_ext
  · rw [Var.BaseOver.lift_top]
    rfl
  · rw [Over.w, Over.w]

end Datum

structure CoeffSystem (R E : Type) [CommRing R] [Field E] where
  ι : Type
  [finite : Fintype ι]
  obj : ι → Datum R E

attribute [instance] CoeffSystem.finite

def Datum.single (P : Datum R E) : CoeffSystem R E := ⟨Unit, fun _ => P⟩


namespace CoeffSystem

variable (L : CoeffSystem R E)

def map (σ : E →+* E') : CoeffSystem R E' := ⟨L.ι, fun i => (L.obj i).map σ⟩
def change (f : R →+* R') : CoeffSystem R' E := ⟨L.ι, fun i => (L.obj i).change f⟩

variable {F : Type} [Field F]

/-- Isomorphism across two presentations.

The two finite disjoint unions are identified by specifying
the pieces in their common refinement (overlaps `W`, empty for masked-out pairs).
On each overlap compare coefficients after passing to
the common refinement torsor (fiber product).
-/
structure Identification (L M : CoeffSystem F E) where
  mask : L.ι → M.ι → Prop
  W (i j) (_ : mask i j) : Var F
  l (i j) (u) : (W i j u).obj ⟶ (L.obj i).X.obj
  r (i j) (u) : (W i j u).obj ⟶ (M.obj j).X.obj
  left (i) : HTheory.Pieces (fun j : {j // mask i j} => l i j.1 j.2)
  right (j) : HTheory.Pieces (fun i : {i // mask i j} => r i.1 j i.2)
  compare (i j u) : ((L.obj i).T.pull (l i j u).left).Identify
    ((M.obj j).T.pull (r i j u).left) (L.obj i).U (M.obj j).U

end CoeffSystem
end OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse
