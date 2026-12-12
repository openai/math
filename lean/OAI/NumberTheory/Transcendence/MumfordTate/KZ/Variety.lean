module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Face
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Simplex
public import OAI.NumberTheory.Transcendence.Geo.Point.SFT
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# The nonsingular-solution variety of the polynomial system

An affine smooth scheme of relative dimension n over ℚ. We take
the quotient algebra by the relations, localized at the vertical
Jacobian. Smoothness by Mathlib's submersive presentation criterion.

We build a diagram on faces of the simplex below; the vertices
will be of this form for systems of equations reparametrized by
`PolyMap.face`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Rect

open Set Filter Topology

open CategoryTheory AlgebraicGeometry MvPolynomial

variable {n m k : ℕ}

namespace Eqns

variable (p : Eqns n m)

abbrev ZeroRing := EqPoly n m ⧸ Ideal.span (range p)

def quot : EqPoly n m →ₐ[ℚ] p.ZeroRing := Ideal.Quotient.mkₐ _ _

abbrev Coord := Localization.Away (p.quot p.J)

def quotLoc : EqPoly n m →ₐ[ℚ] p.Coord :=
  (IsScalarTower.toAlgHom ℚ p.ZeroRing p.Coord).comp p.quot


/-! ## Smoothness -/

section
open Algebra Algebra.PreSubmersivePresentation

def presentation : PreSubmersivePresentation ℚ p.ZeroRing (Fin n ⊕ Fin m) (Fin m) :=
  .naive Sum.inr Sum.inr_injective

lemma presentation_jacobian : p.presentation.jacobian = p.quot p.J := by
  rw [jacobian_eq_jacobiMatrix_det]
  have h : p.presentation.jacobiMatrix.det = p.J := by
    rw [J]
    congr 1; ext i j : 1
    exact jacobiMatrix_naive ..
  rw [h]
  rfl

-- The composition-of-presentations argument as also used in
-- Mathlib/RingTheory/Polynomial/UniversalFactorizationRing.
theorem standard : IsStandardSmoothOfRelativeDimension n ℚ p.Coord := by
  let L := SubmersivePresentation.localizationAway p.Coord (p.quot p.J)
  let E : SubmersivePresentation ℚ p.Coord _ _ := {
    toPreSubmersivePresentation := L.toPreSubmersivePresentation.comp p.presentation
    jacobian_isUnit := by
      rw [comp_jacobian_eq_jacobian_smul_jacobian, presentation_jacobian, Algebra.smul_def]
      exact (IsLocalization.Away.algebraMap_isUnit _).mul L.jacobian_isUnit }
  apply E.isStandardSmoothOfRelativeDimension
  simp [Presentation.dimension]
  omega

end

lemma smoothSp :
    SmoothOfRelativeDimension n (Sp.map (algebraMap ℚ p.Coord)) := by
  apply (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension n)).mpr
  exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
    ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap _).mpr p.standard)

@[implicit_reducible] def space : SchFT ℚ where
  X := Sp p.Coord
  π := Sp.map (algebraMap ℚ p.Coord)
  sft := by
    have := p.smoothSp
    have := SmoothOfRelativeDimension.smooth n (Sp.map (algebraMap ℚ p.Coord))
    exact {}

instance : IsAffine p.space.X := inferInstanceAs (IsAffine (Sp _))

instance : SmoothOfRelativeDimension n p.space.π := p.smoothSp

instance : Smooth p.space.π := SmoothOfRelativeDimension.smooth n _

/-! ## Universal solution -/

def x (i : Fin n) : p.Coord := p.quotLoc (X (.inl i))
def y (i : Fin m) : p.Coord := p.quotLoc (X (.inr i))

lemma aeval_xy : aeval (Sum.elim p.x p.y) = p.quotLoc := by
  ext i
  rw [aeval_X]
  cases i <;> rfl

lemma fraction (a : p.Coord) :
    ∃ (l : ℕ) (q : EqPoly n m), a * p.quotLoc p.J ^ l = p.quotLoc q := by
  obtain ⟨l, b, h⟩ := IsLocalization.Away.surj (p.quot p.J) a
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
  exact ⟨l, q, h⟩

lemma unit_J : IsUnit (p.quotLoc p.J) :=
  IsLocalization.Away.algebraMap_isUnit (p.quot p.J)

lemma sol : p.Sol p.x p.y := by
  rw [Sol, p.aeval_xy]
  refine ⟨fun i => ?_, p.unit_J⟩
  have e : p.quot (p i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (mem_range_self _))
  rw [quotLoc, AlgHom.comp_apply, e, map_zero]

variable {A : Type} [CommRing A] [Algebra ℚ A]

lemma map_quotLoc (f : p.Coord →ₐ[ℚ] A) (q : EqPoly n m) :
    f (p.quotLoc q) = aeval (Sum.elim (f ∘ p.x) (f ∘ p.y)) q := by
  rw [← p.aeval_xy, comp_aeval_apply]
  congr 2
  funext i
  cases i <;> rfl

lemma hom_ext {f g : p.Coord →ₐ[ℚ] A} (hx : ∀ i, f (p.x i) = g (p.x i))
    (hy : ∀ i, f (p.y i) = g (p.y i)) : f = g := by
  apply IsLocalization.algHom_ext (Submonoid.powers (p.quot p.J))
  refine AlgHom.ext (fun z => ?_)
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective z
  change f (p.quotLoc q) = g (p.quotLoc q)
  rw [p.map_quotLoc, p.map_quotLoc]
  congr 3 <;> exact funext (by assumption)

section
variable {p} {xx : Fin n → A} {yy : Fin m → A} (h : p.Sol xx yy)

include h

def Sol.zeroLift : p.ZeroRing →ₐ[ℚ] A :=
  Ideal.Quotient.liftₐ _ (aeval (Sum.elim xx yy)) (by
    change Ideal.span _ ≤ RingHom.ker (aeval (Sum.elim xx yy))
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact h.1 i)

lemma Sol.zeroLift_quot (q : EqPoly n m) :
    h.zeroLift (p.quot q) = aeval (Sum.elim xx yy) q := rfl

def Sol.lift : p.Coord →ₐ[ℚ] A :=
  IsLocalization.Away.liftAlgHom (p.quot p.J) (f := h.zeroLift) h.2

lemma Sol.lift_quotLoc (q : EqPoly n m) :
    h.lift (p.quotLoc q) = aeval (Sum.elim xx yy) q := by
  erw [Sol.lift, IsLocalization.Away.liftAlgHom_apply]
  exact IsLocalization.Away.lift_eq _ _ (p.quot q)

@[simp] lemma Sol.lift_x (i) : h.lift (p.x i) = xx i := by
  rw [x, h.lift_quotLoc, aeval_X]
  rfl

@[simp] lemma Sol.lift_y (i) : h.lift (p.y i) = yy i := by
  rw [y, h.lift_quotLoc, aeval_X]
  rfl

def Sol.point (s : (Sp ℚ).pt A) : p.space.pt s :=
  ⟨Sp.pt h.lift.toRingHom, Sp.ptEquiv.injective (Subsingleton.elim _ _)⟩

end

/-! ## Maps induced by base polynomials -/

variable {d : ℕ}

def Maps (q : Eqns k m) (f : PolyMap n k) : Prop :=
  q.Sol (f.atX p.x) p.y

namespace Maps

variable {p} {q : Eqns k m} {f : PolyMap n k} (h : p.Maps q f)

def comap : q.Coord →ₐ[ℚ] p.Coord := Sol.lift h

def arrow : p.space ⟶ q.space where
  hom := Sp.map h.comap.toRingHom
  over := by
    change Sp.map _ ≫ Sp.map _ = Sp.map _
    rw [← Sp.map_comp]
    exact congrArg _ (Subsingleton.elim _ _)

lemma sol {xx : Fin n → A} {yy : Fin m → A} (hx : p.Sol xx yy) (h : p.Maps q f) :
    q.Sol (f.atX xx) yy := by
  have h' := Sol.map h hx.lift
  rwa [f.map_atX hx.lift, show hx.lift ∘ p.x = xx from funext hx.lift_x,
    show hx.lift ∘ p.y = yy from funext hx.lift_y] at h'

lemma lift_comp {xx : Fin n → A} {yy : Fin m → A} (hx : p.Sol xx yy) :
    hx.lift.comp h.comap = (h.sol hx).lift := by
  apply q.hom_ext
  · intro i
    change hx.lift ((Sol.lift h) (q.x i)) = _
    rw [show (Sol.lift h) (q.x i) = f.atX p.x i from Sol.lift_x h i, (h.sol hx).lift_x]
    exact congrFun ((f.map_atX hx.lift _).trans (congrArg _ (funext hx.lift_x))) i
  · intro i
    change hx.lift ((Sol.lift h) (q.y i)) = _
    rw [show (Sol.lift h) (q.y i) = p.y i from Sol.lift_y h i, hx.lift_y, (h.sol hx).lift_y]

lemma pt_point {xx : Fin n → A} {yy : Fin m → A}
    (hx : p.Sol xx yy) (s : (Sp ℚ).pt A) :
    h.arrow.pt (hx.point s) = (h.sol hx).point s := by
  apply Subtype.ext
  change Scheme.Hom.pt (Sp.map _) (Sp.pt _) = Sp.pt _
  rw [Sp.map_pt, Sp.toRingHom_pt, ← h.lift_comp]
  rfl

lemma arrow_congr_source {p' : Eqns n m} {f' : PolyMap n k}
    (h' : p'.Maps q f') (e : p = p') (ef : f = f') :
    h.arrow = eqToHom (congrArg space e) ≫ h'.arrow := by
  cases e; cases ef; simp

variable {r : Eqns d m} {g : PolyMap k d} (h' : q.Maps r g)

include h h' in
lemma trans : p.Maps r (g.comp f) := by
  rw [Maps, g.atX_comp]
  exact h'.sol h

lemma arrow_comp : h.arrow ≫ h'.arrow = (h.trans h').arrow := by
  apply SFT.Hom.ext
  change Sp.map _ ≫ Sp.map _ = Sp.map _
  rw [← Sp.map_comp]
  suffices e : h.comap.comp h'.comap = (h.trans h').comap from
    congrArg (fun z => Sp.map z.toRingHom) e
  change (Sol.lift h).comp h'.comap = _
  erw [h'.lift_comp h]
  apply r.hom_ext <;> intro i <;> simp [comap, PolyMap.atX_comp]

end Maps

lemma maps_pull (f : PolyMap k n) (g : PolyMap d n) (e : PolyMap k d)
    (he : f = g.comp e) : (p.pull f).Maps (p.pull g) e := by
  subst f
  rw [Maps, sol_pull, ← g.atX_comp]
  exact (p.sol_pull ..).mp (sol _)

end Eqns

/-! ## Diagram on faces of a simplex -/

/-- Index of a k-face in the n-simplex. -/
abbrev FaceIdx (n k : ℕ) :=
  {α : Fin (k+1) → Fin (n+1) // StrictMono α}

namespace FaceIdx

lemma le (i : FaceIdx n k) : k ≤ n := by
  simpa using Fintype.card_le_of_injective i.val i.property.injective

def top (n : ℕ) : FaceIdx n n := ⟨id, strictMono_id⟩

def facet (i : FaceIdx n (k+1)) (a : Fin (k+2)) : FaceIdx n k :=
  ⟨i.val ∘ a.succAbove, i.property.comp (Fin.strictMono_succAbove a)⟩

def short (n : ℕ) : (Σ k, FaceIdx n k) ≃ (Σ k : Fin (n+1), FaceIdx n k) where
  toFun i := ⟨⟨i.1, Nat.lt_succ_of_le (le i.2)⟩, i.2⟩
  invFun i := ⟨i.1.val, i.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[implicit_reducible] def fintype (n : ℕ) : Fintype (Σ k, FaceIdx n k) := by
  classical
  exact Fintype.ofEquiv _ (short n).symm

lemma steps {a b : Fin (k+2)} (h : a ≤ b) :
    a.castSucc.succAbove ∘ b.succAbove = b.succ.succAbove ∘ a.succAbove :=
  congrArg (fun f => fun i => f.toOrderHom i) (SimplexCategory.δ_comp_δ h).symm

lemma facet_facet (i : FaceIdx n (k+2)) {a b : Fin (k+2)} (h : a ≤ b) :
    (i.facet a.castSucc).facet b = (i.facet b.succ).facet a :=
  Subtype.ext (congrArg (fun f => i.val ∘ f) (steps h))

end FaceIdx

namespace Eqns

variable (p : Eqns n m)

def onFace (i : FaceIdx n k) := p.pull (PolyMap.face i.val)

lemma mapsFacet (i : FaceIdx n (k+1)) (a : Fin (k+2)) :
    (p.onFace (i.facet a)).Maps (p.onFace i) (PolyMap.face a.succAbove) :=
  p.maps_pull _ _ _ (PolyMap.face_comp i.val a.succAbove)

lemma Maps.square {p p' : Eqns k m} {q q' : Eqns (k+1) m} {r : Eqns n m}
    {f f' : PolyMap k (k+1)} {g g' : PolyMap (k+1) n}
    (a : p.Maps q f) (b : q.Maps r g) (a' : p'.Maps q' f') (b' : q'.Maps r g')
    (e : p = p') (ef : g.comp f = g'.comp f') (he : p.space = p'.space) :
    a.arrow ≫ b.arrow = eqToHom he ≫ a'.arrow ≫ b'.arrow :=
  (a.arrow_comp b).trans (((a.trans b).arrow_congr_source (a'.trans b') e ef).trans
    (congrArg (fun z => eqToHom he ≫ z) (a'.arrow_comp b').symm))


/-- The diagram on faces, using each base restriction of the system. -/
@[implicit_reducible] def diagram : FaceData (SchFT ℚ) where
  I := FaceIdx n
  fintype := FaceIdx.fintype n
  face := FaceIdx.facet
  face_face := FaceIdx.facet_facet
  X i := (p.onFace i).space
  δ i a := (p.mapsFacet i a).arrow
  δ_δ i a b h := by
    refine Maps.square
      (p.mapsFacet (i.facet a.castSucc) b) (p.mapsFacet i a.castSucc)
      (p.mapsFacet (i.facet b.succ) a) (p.mapsFacet i b.succ)
      (congrArg p.onFace (FaceIdx.facet_facet i h)) ?_ (congrArg (fun j => (p.onFace j).space)
        (FaceIdx.facet_facet i h))
    rw [← PolyMap.face_comp, ← PolyMap.face_comp, FaceIdx.steps h]

lemma diagram_dimension (i : p.diagram.cell.ι) : i.1 ≤ n :=
  FaceIdx.le i.2

lemma diagram_smooth (i : p.diagram.cell.ι) :
    SmoothOfRelativeDimension i.1 (p.diagram.cell.X i).π :=
  inferInstanceAs (SmoothOfRelativeDimension i.1 (p.onFace i.2).space.π)

lemma diagram_affine (i : p.diagram.cell.ι) : IsAffine (p.diagram.cell.X i).X :=
  inferInstanceAs (IsAffine (p.onFace i.2).space.X)

end Eqns

namespace Leaf

def onFace (l : Leaf n) (i : FaceIdx n k) : Leaf k :=
  l.pull (PolyMap.face i.val)

lemma Good.onFace {l : Leaf n} (h : l.Good) (i : FaceIdx n k) :
    (l.onFace i).Good :=
  h.pull _ (PolyMap.face_maps i.val)

lemma val_onFace_top (l : Leaf n) (t : BoxSpace n) (ht : t ∈ Betti.ordered n) :
    (l.onFace (FaceIdx.top n)).val t = l.val t := by
  obtain ⟨s, rfl⟩ := Betti.range_times.symm ▸ ht
  change l.val ((PolyMap.face id).atX _) = _
  rw [PolyMap.face_times, Betti.simplexMap_id]
  rfl

lemma y_facet (l : Leaf n) (i : FaceIdx n (k+1)) (a : Fin (k+2))
    (t : BoxSpace k) :
    (l.onFace (i.facet a)).y t =
      (l.onFace i).y ((PolyMap.face a.succAbove).atX t) := by
  change l.y ((PolyMap.face (i.val ∘ a.succAbove)).atX _) = _
  rw [PolyMap.face_comp, PolyMap.atX_comp]; rfl

end Leaf
end OAI.NumberTheory.Transcendence.Rect
