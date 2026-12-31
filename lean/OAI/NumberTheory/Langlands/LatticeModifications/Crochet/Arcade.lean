module

public import OAI.NumberTheory.Langlands.AG.AmpleAPI
public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.AG.ChartedDefs
public import OAI.NumberTheory.Langlands.AG.Coin
public import OAI.NumberTheory.Langlands.AG.GD.GDRestrict
public import OAI.NumberTheory.Langlands.AG.QC.Line.Frame
public import OAI.NumberTheory.Langlands.AG.PerfectionLocal
public import OAI.NumberTheory.Langlands.AG.QC.Surjective
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.Rule
import OAI.NumberTheory.Langlands.AG.Torsor
import OAI.NumberTheory.Langlands.SpacePullback
import OAI.NumberTheory.Langlands.HasRank.BasisOpen

/-!
# The shop roof of a frame arcade

For a framed presentation of a line we require a charted space carrying
a frame of the line, with a choice of coefficients presenting the frame.
All such choices over perfect rings admit lifts to the space.

When we restrict from pricing the charted model to its special fiber we
refine the frame arcade to a roof, using perfect cores. This permits
descent of the prices, which are provided on perfect-local spaces.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crochet

open Langlands

open _root_.CategoryTheory Langlands.AG Space

variable {k : Type} [Field k] {X Y : Space k} {L : QC.Line X}
  {ι : Type} [Fintype ι]

structure Arcade (p : ℕ) (q : QC.column X ι ⟶ L.sheaf) where
  space : Space k
  chart : Charted space
  π : space ⟶ X
  wire {A} : space A → ι → A
  map {A B : CommAlgCat.{0} k} (φ : A ⟶ B) (y) (i) : φ (wire y i) = wire (space.map φ y) i
  frame {A} (y : space A) : L.Frame (π.app y)
  vec {A} (y : space A) : (frame y).vec = q.app _ (wire y)
  lift {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A) (w : ι → A) (e : L.Frame x) :
    e.vec = q.app x w → ∃ y, π.app y = x ∧ wire y = w

variable {A B : CommAlgCat.{0} k}

lemma frame_local (L : QC.Line X) (x : X A) :
    ZLocal A fun φ => Nonempty (L.Frame (X.map φ x)) := by
  intro q
  obtain ⟨s, hs, h⟩ := HasRank.basis_open (ι := Unit)
    (show HasRank _ _ _ from by simpa using L.isLine x) q
  refine ⟨s, hs, fun _ φ hφ => ?_⟩
  obtain ⟨e⟩ := h _ (L.sheaf.isBC φ (x := x) rfl) hφ
  exact ⟨⟨e.equivFun.trans (LinearEquiv.funUnique ..)⟩⟩

namespace Arcade

variable {p : ℕ} {q : QC.column X ι ⟶ L.sheaf} (a : Arcade p q)

lemma frame_map (φ : A ⟶ B) (y : a.space A) :
    (a.frame y).map φ (a.π.naturality φ y).symm = a.frame (a.space.map φ y) := by
  apply QC.Line.Frame.ext
  rw [QC.Line.Frame.vec_map, a.vec, a.vec, ← q.naturality]
  congr 1
  exact funext (a.map φ y)

variable [Fact p.Prime] [CharP k p] [PerfectRing k p]
  (f : Y ⟶ X)

/-- Perfect-local roof chart on restriction. -/
abbrev roof := (pb f a.π).onCore p

def roofMap : a.roof f ⟶ Y :=
  (pb f a.π).coreProj p ≫ pb.fst _ _

def eave : a.roof f ⟶ a.space :=
  (pb f a.π).coreProj p ≫ pb.snd _ _

lemma roof_comm : a.roofMap f ≫ f = a.eave f ≫ a.π := by
  rw [roofMap, eave, Category.assoc, Category.assoc, pb.condition]

lemma roof_perfect [PerfectRing A p] (y : Y A) (z : a.space A)
    (e : f.app y = a.π.app z) :
    ∃ r : a.roof f A, (a.roofMap f).app r = y ∧ (a.eave f).app r = z := by
  let b : pb f a.π A := ⟨(y,z),e⟩
  let r : a.roof f A := (pb f a.π).map (inv (core.proj p A)) b
  have h : ((pb f a.π).coreProj p).app r = b := by
    change (pb f a.π).map _ ((pb f a.π).map _ b) = b
    rw [← Space.map_comp, IsIso.inv_hom_id, Space.map_id]
  refine ⟨r, ?_, ?_⟩
  · rw [roofMap, comp_app, h]; rfl
  · rw [eave, comp_app, h]; rfl

lemma roof_zar [PerfectLocal p Y] (h : QC.Surjective q) :
    ZarSurj (a.roofMap f) := by
  apply zarSurj_perfect p
  intro A _ y
  have hl : PLocal p A fun φ => Nonempty (L.Frame (f.app (Y.map φ y))) :=
    (frame_local L (f.app y)).mono (fun φ h _ => by dsimp only; rw [f.naturality]; exact h)
  apply hl.close
  rintro B C _ φ ψ ⟨e⟩
  obtain ⟨w, hw⟩ := h _ e.vec
  obtain ⟨z, hz, _⟩ := a.lift _ w e hw.symm
  obtain ⟨r, hr, _⟩ := a.roof_perfect f _ _ hz.symm
  refine ⟨(a.roof f).map ψ r, ?_⟩
  rw [(a.roofMap f).naturality, hr, Space.map_comp]

end Arcade

lemma restrict_perfect (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    (G : GD X) [PerfectLocal p X] [PerfectLocal p Y] [PerfectLocal p G.arr] (f : Y ⟶ X) :
    PerfectLocal p (G.restrict f).arr := by
  let H := G.restrict f
  have sq : IsPullback (G.restrictMap f).arr (prod.lift H.src H.tgt)
      (prod.lift G.src G.tgt) (prod.map f f) := by
    refine Space.isPullback_of_app (hom_ext fun A a => ?_) (fun _ _ _ hv hp => ?_)
      (fun _ x y h => ?_)
    · exact Prod.ext a.edge.src a.edge.tgt
    · exact GD.Restrict.Arrow.ext (congrArg Prod.fst hp) (congrArg Prod.snd hp) hv
    · exact ⟨⟨y.1, y.2, x, congrArg Prod.fst h, congrArg Prod.snd h⟩, rfl, rfl⟩
  exact sq.perfectLocal p

end OAI.NumberTheory.Langlands.LatticeModifications.Crochet

/-!
## Building the frame arcade

Open condition on the framing vector. We may add perfect coordinates
since on perfect rings we can choose them freely.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crochet

open _root_.CategoryTheory AG Space

variable {k : Type} [Field k]

private lemma qp_spec [AmpleAPI] (A : CommAlgCat.{0} k) [Algebra.FiniteType k A] :
    QP (Spec A) := by
  apply QuasiProjMap.qp
  have h := (IsAffine.spec A).affine IsAffine.pt (toPt _)
  refine ⟨?_, QC.Line.one _, h.quasiAffine.relAmple _⟩
  let f : baseAlg k ⟶ A := CommAlgCat.ofHom (Algebra.ofId k A)
  have e : toPt (Spec A) = Spec.map f ≫ (ptIso k).inv := Subsingleton.elim _ _
  rw [e]
  apply FiniteType.comp ((finiteType_spec f).mpr _) (FiniteType.of_isIso _)
  exact (RingHom.finiteType_algebraMap (A := k) (B := A)).mpr inferInstance

variable [AmpleAPI] [ChartedAPI k] (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
  {X : Space k}

private lemma leads (hx : Charted X) (ι : Type) [Fintype ι] :
    ∃ (Y : Space k) (_ : Charted Y) (f : Y ⟶ X) (t : (QC.column Y ι).Sec),
      ∀ (A : CommAlgCat.{0} k) [PerfectRing A p] (x : X A) (w : ι → A),
        ∃ y, f.app y = x ∧ (t.eval y : ι → A) = w := by
  let B := CommAlgCat.of k (MvPolynomial ι k)
  let Z := Spec B
  let Y := X ×ₛ Z.perfection p
  have : Algebra.FiniteType k B := inferInstanceAs (Algebra.FiniteType k (MvPolynomial ι k))
  have hy : Charted Y := hx.prod ((qp_spec B).perfection p).charted
  let g : Y ⟶ Z := prod.snd ≫ perfection.proj p Z
  let t : (QC.column Y ι).Sec :=
    ⟨fun y i => CommAlgCat.Hom.hom (g.app y : B ⟶ _) (MvPolynomial.X i), by
      rintro A C y _ φ rfl
      rw [g.naturality]; rfl⟩
  refine ⟨Y, hy, prod.fst, t, ?_⟩
  intro A _ x w
  let u : Z A := CommAlgCat.ofHom (MvPolynomial.aeval w)
  obtain ⟨z,hz⟩ := (perfection.proj_bijective p (X := Z)).surjective u
  refine ⟨(x,z), rfl, funext fun i => ?_⟩
  change CommAlgCat.Hom.hom ((perfection.proj p Z).app z : B ⟶ _) (MvPolynomial.X i) = _
  rw [hz]
  exact MvPolynomial.aeval_X _ _

lemma Arcade.build (hx : Charted X) {ι : Type} [Fintype ι] {L : QC.Line X}
    (q : QC.column X ι ⟶ L.sheaf) : Nonempty (Arcade p q) := by
  obtain ⟨Y, hy, f, t, ht⟩ := leads p hx ι
  let s : (L.pull f).sheaf.Sec := t.map ((QC.pull f).map q)
  let E {A} (y : s.away.space A) :=
    (s.away_mem_line y.val).mp y.property
  refine ⟨{
    space := s.away.space
    chart := hy.openImm (openImm_onSet
      (s.isOpen_nonvanishing (L.pull f).isLine.isBundle))
    π := s.away.ι ≫ f
    wire y := t.eval y.val
    map φ y i := ?_
    frame y := ⟨(E y).choose.coeffL⟩
    vec y := (E y).choose_spec
    lift := ?_
  }⟩
  · exact congrFun (t.naturality φ (x := y.val) rfl) i
  · intro A _ x w e he
    obtain ⟨y,rfl,rfl⟩ := ht A x w
    exact ⟨⟨y,(s.away_mem_line y).mpr ⟨e.pull f,he⟩⟩, rfl, rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Crochet
