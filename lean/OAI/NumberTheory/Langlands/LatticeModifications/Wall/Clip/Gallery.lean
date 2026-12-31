module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip.Exhibit
public import OAI.NumberTheory.Langlands.AG.Grass.Lift
public import OAI.NumberTheory.Langlands.AG.AmpleAPI
public import OAI.NumberTheory.Langlands.AG.ProjSpaceBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.BSCourt
public import OAI.NumberTheory.Langlands.AG.Bev.Cuts
public import OAI.NumberTheory.Langlands.AG.Grass.API
import OAI.NumberTheory.Langlands.AG.QC.AmpleLocus
import OAI.NumberTheory.Langlands.AG.Bev.BaseChange
import OAI.NumberTheory.Langlands.LatticeModifications.Shine
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.SchemeFpqc
import Mathlib.RingTheory.WittVector.DiscreteValuationRing

/-!
# Exceptional projectivization and gallery

Tools to apply exhibits at a marker.
-/

@[expose] public section
noncomputable section

/-!
Descent of the points-to map to a morphism into projectivization of
the residue sheaf, and identification of the line (including equivariance).
Helpers for factorization of discrete maps. Financing by an ample
combination of panels.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip

open AG Space _root_.CategoryTheory

section
variable {k : Type} [CommRing k] {X Y Z : Space k} {H : GD X}

lemma invariant {f : X ⟶ Y} (m : H.Map (GD.discrete Y) f)
    {A} {x y : X A} {a} (e : H.Edge a x y) : f.app x = f.app y :=
  (e.push m).src.symm.trans (e.push m).tgt

def toDiscrete (f : X ⟶ Y)
    (h : ∀ ⦃A⦄ ⦃x y : X A⦄ ⦃a⦄, H.Edge a x y → f.app x = f.app y) :
    H.Map (GD.discrete Y) f where
  arr := H.src ≫ f
  src _ := rfl
  tgt a := h (a := a) ⟨rfl,rfl⟩
  comp a b l := congrArg f.app (H.src_comp a b l)

/-- Factor the map along a mono. -/
def throughMono {f : X ⟶ Y} (m : H.Map (GD.discrete Y) f)
    {g : X ⟶ Z} {i : Z ⟶ Y} (s : g ≫ i = f) (h : Mono i) :
    H.Map (GD.discrete Z) g :=
  toDiscrete g (fun A _ _ _ e => (Space.mono_iff_injective _).mp h A
    (invariant (f := g ≫ i) (s.symm ▸ m) e))

/-- Any factorization of a map to a discrete target is also cartesian on
pullbacks of equivariant line classes. -/
lemma discrete_triangle {f : X ⟶ Y} (m : H.Map (GD.discrete Y) f)
    {g : X ⟶ Z} (n : H.Map (GD.discrete Z) g)
    (i : Z ⟶ Y) (s : g ≫ i = f) (x : EPicR (GD.discrete Y)) :
    EPicR.pull n (EPicR.pull ((GD.discrete Y).fromDiscrete i) x) = EPicR.pull m x := by
  subst f
  let l := n.trans ((GD.discrete Y).fromDiscrete i)
  rw [← EPicR.pull_comp,pull_eq_of_arr (a := l) (b := m) rfl
    (hom_ext fun _ a => (l.src a).trans (m.src a).symm)]

private lemma point_ext {M : QC X} {r : ℕ} {A} (x y : Grass M r A) (e : x.base = y.base)
    (h : ∀ v, v ∈ x.pt.kernel ↔ M.map (𝟙 A) ((X.map_id _).trans e) v ∈ y.pt.kernel) :
    x = y := by
  rcases x with ⟨b,p⟩
  rcases y with ⟨c,q⟩
  obtain rfl : b = c := e
  refine congrArg (Grass.Point.mk b) (QuotientPoint.ext ?_)
  ext v
  refine (h v).trans ?_
  rw [M.map_id]

end

open _root_.WittVector
variable {R : Roster} {Z : Space (WittVector R.p R.k)}
  {Y : Space R.k} {H : GD Y}

abbrev residue (Q : QC Z) := (QC.baseChange (constantCoeff (p := R.p))).obj Q

namespace PointsTo
variable {Q : QC Z} {g : Y ⟶ Z.baseChange constantCoeff}
  {m : H.Map (GD.discrete _) g} {l : ELine H}
  (p : PointsTo Q g m l)
  {A : R.Alg} {y y' : Y A} {a : H.arr A}

/-- Route to the exceptional space. -/
def route : Y ⟶ ProjB (residue Q) :=
  Grass.lift g _ l.isLine p.quotient p.onto

lemma edge (e : H.Edge a y y') : p.route.app y = p.route.app y' := by
  refine point_ext _ _ (invariant m e) (fun v => ?_)
  change p.quotient.app y v = 0 ↔
    p.quotient.app y' (Exception.cross Q (invariant m e) v) = 0
  erw [p.equiv e,map_eq_zero_iff _ (l.sheaf.act_bij e).injective]

def routeMap : H.Map (GD.discrete _) p.route := toDiscrete _ fun _ _ _ _ => p.edge

def iso : (QC.pull p.route).obj (Grass.Q (residue Q) 1) ≅ l.sheaf.val :=
  Grass.liftIso g _ l.isLine p.quotient p.onto

lemma iso_app (v : (residue Q).obj (g.app y)) :
    p.iso.hom.app y ((Grass.q _ _).app (p.route.app y) v) = p.quotient.app y v :=
  Grass.liftIso_hom_app ..

lemma iso_edge (e : H.Edge a y y')
    (w : (Grass.Q (residue Q) 1).obj (p.route.app y)) :
    p.iso.hom.app y' ((Grass.Q _ _).map (𝟙 A)
      (((ProjB (residue Q)).map_id _).trans (p.edge e)) w) =
    l.sheaf.act e (p.iso.hom.app y w) := by
  obtain ⟨v,rfl⟩ := Grass.surjective_q _ _ (p.route.app y) w
  erw [← (Grass.q _ _).naturality, p.iso_app,p.iso_app]
  exact p.equiv e (invariant m e) v

end PointsTo

section
open QC GD
variable {k : Type} [CommRing k] {X : Space k}

lemma weak_generated (L : ELine (discrete X)) (h : L.sheaf.val.Generated) :
    EPicR.cls L ∈ (discrete X).weak := by
  intro b
  obtain ⟨s,hs⟩ := L.val.generated_iff.mp h b.pt
  refine b.eval_nonneg L s ?_ hs
  rintro _ _ _ _ ⟨rfl,rfl⟩
  exact L.sheaf.act_id _

private lemma tensor_surj {M N M' N' : QC X} {f : M ⟶ M'} {g : N ⟶ N'}
    (hf : Surjective f) (hg : Surjective g) : Surjective (tensorHom f g) := by
  intro A x
  exact TensorProduct.map_surjective (g := f.appL x) (g' := g.appL x) (hf x) (hg x)

lemma generated_O1 (M : QC X) (L : Line X) (h : (M.tensor L.sheaf).Generated) :
    ((ProjB.O1 M).mul (L.pull (Grass.π M 1))).sheaf.Generated := by
  have h₁ := h.pull (Grass.π M 1)
  rw [pull_tensor] at h₁
  apply h₁.quot (f := tensorHom (Grass.q M 1) (𝟙 _))
  exact tensor_surj (Grass.surjective_q _ _) (fun _ _ => Function.surjective_id)

set_option backward.isDefEq.respectTransparency.types false in
/-- An integral credit. -/
lemma credit_int {ι : Type} [Fintype ι] [AmpleAPI] (M : QC X) (hm : M.IsFinite)
    (P : ι → Line X)
    (h : ∃ L : Line X, Ample L ∧ ∃ r : ι → ℤ, L.cls = ∑ i, r i • (P i).cls) :
    ∃ T : Line (ProjB M), T.sheaf.Generated ∧ ∃ r : ι → ℤ,
      T.cls = (∑ i, r i • ((P i).pull (Grass.π M 1)).cls) - (ProjB.O1 M).dual.cls := by
  obtain ⟨L,hL,r,hr⟩ := h
  obtain ⟨n,hn⟩ := (hL.eventually_generated hm).exists
  refine ⟨_,generated_O1 M (L.pow n) hn,n • r, ?_⟩
  rw [Line.cls_mul,Line.cls_dual,sub_neg_eq_add,add_comm,← Pic.pull_cls,Line.cls_pow,hr]
  simp only [Finset.smul_sum, smul_smul, map_sum, map_zsmul, Pic.pull_cls]
  rfl

end
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip

/-!
The geometry sufficient to clip: a "gallery". It includes
the incidence ideal, an ideal sheaf presentation, and
base-change properties at residue. And it includes
the panel map to line classes on the ambient, whose
integral span must contain an ample.

Each marker over the Witt ring meets these hypotheses (last theorem).
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip

open AG Space _root_.CategoryTheory _root_.WittVector
variable {R : Roster} {S : Shape R} {Z : Space (WittVector R.p R.k)}
  {D : Space R.k} {i : D ⟶ Z.baseChange constantCoeff}
  {I : QIdeal Z} {L : S.Panel → QC.Line (Z.baseChange constantCoeff)}

structure Gallery (S : Shape R) (I : QIdeal Z) (i : D ⟶ Z.baseChange constantCoeff)
    (L : S.Panel → QC.Line (Z.baseChange constantCoeff)) where
  sheaf : FpqcSheaf (Z.baseChange constantCoeff)
  fg : I.FG
  Q : QC Z
  m : Q ⟶ QC.unit Z
  image : QC.imageIdeal m = I
  cuts : Bev.Cuts i ((QC.baseChange constantCoeff).map m)
  finite : (residue Q).IsFinite
  shine : ∃ A, Ample A ∧ ∃ r : S.Panel → ℤ, A.cls = ∑ k, r k • (L k).cls

namespace Gallery
variable (g : Gallery S I i L)

abbrev Q₁ := residue g.Q
abbrev m₁ : g.Q₁ ⟶ QC.unit _ := (QC.baseChange constantCoeff).map g.m

abbrev π := Grass.π g.Q₁ 1

include g in
lemma lift {Y : Space R.k} (f : Y ⟶ Z.baseChange constantCoeff)
    (hf : ∀ ⦃A⦄ (y : Y A), I.val (f.app y) = ⊥) :
    ∃ h, h ≫ i = f := by
  apply (g.cuts.defines.lift f).mpr
  refine QIdeal.ext fun y => ?_
  change (QC.imageIdeal g.m).val (f.app y) = ⊥
  rw [g.image]
  exact hf y

end Gallery

open Rialto

/-- A marker on the cast space over Witt vectors, with any indexing
of the panel lines, yields a gallery. -/
lemma gallery [CourtAPI] [Grass.API] [AmpleAPI] {n : ℕ} {E : Type} {P : Profile n E}
    {a : Mosaic P.word} (z : P.Marker a (WittVector R.p R.k)) (idx : P.Panel ≃ S.Panel) :
    Nonempty (Gallery S z.closed.ideal (z.baseChange constantCoeff).ι
      (fun k => P.castLine a R.k (idx.symm k))) := by
  have w := (P.cast_court a (WittVector R.p R.k)).qp
  have b : QP ((P.castSpace a (WittVector R.p R.k)).baseChange constantCoeff) :=
    (P.cast_court a R.k).qp
  obtain ⟨Q,m,cm⟩ := Bev.exists_cuts z.closed
  have cm' := cm.baseChange z.court.smooth.flat constantCoeff
  refine ⟨⟨inferInstance, cm.fg (QP.finiteType _).1, Q,m,cm.image,cm',
    cm'.finite (QP.finiteType _).1,?_⟩⟩
  obtain ⟨A,h,r,hr⟩ := P.cast_ample a R.k
  exact ⟨A,h,r ∘ idx.symm,hr.trans (idx.symm.sum_comp _).symm⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip
