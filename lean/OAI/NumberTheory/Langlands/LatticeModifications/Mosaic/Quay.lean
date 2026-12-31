module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Aiming
public import OAI.NumberTheory.Langlands.LatticeModifications.Wharf
public import OAI.NumberTheory.Langlands.LatticeModifications.Split
import OAI.NumberTheory.Langlands.FlagPoint.Adapted
import OAI.NumberTheory.Langlands.IsBC.LiftEquiv

/-!
# Parametrizing returns by templates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mosaic
open Function Polygon Module

variable {A R B : Type} [CommRing A] [CommRing R] [Algebra A R] [CommRing B]
  {z : A} {t : Rˣ} {π : A →+* B}

variable {n : ℕ} {E : Type} {w : List (Step n E)} (a : Mosaic w)
  (l : a.Levels)

private lemma liftBasis (surj : Surjective π) (un : ∀ x, IsUnit (π x) → IsUnit x)
    {M : Type} [AddCommGroup M] [Module A M] (old : Basis (Fin n) A M)
    (target : Basis (Fin n) B (Change π M)) :
    ∃ b : Basis (Fin n) A M, (isBC_toChange π _).basis b = target := by
  have p : HasRank A M n := by
    simpa using (HasRank.pi ..).equiv old.equivFun.symm
  obtain ⟨d,hd⟩ := (isBC_toChange π _).exists_equiv_of_quotient
    (isBC_toChange π _) p p surj un
    (((isBC_toChange π _).basis old).equiv target (.refl _))
  refine ⟨old.map d, ?_⟩

  ext i : 1
  rw [IsBC.basis_apply,Basis.map_apply,hd,← (isBC_toChange π _).basis_apply old,Basis.equiv_apply]
  rfl

variable (A R n) in
abbrev shore := Columns.span A (1 : Mat n R)

variable (H : Leg z π) (inj : Injective (algebraMap A R)) (e : algebraMap A R z = t)

include inj e in
private lemma exists_keel (β : Basis (Fin n) A (shore A R n)) :
    ∃ g : Mat n A, ∀ d, Columns.span A (send (algebraMap A R) g * dial t d) =
      (Inverts.of_unit e).diagSpan (fun i => (β i : Fin n → R)) d := by
  obtain ⟨g,hg⟩ := Columns.lin.surjective
    (β.equivFun.symm.trans (Columns.coords inj rfl))
  have s j : (send (algebraMap A R) g).val.col j = (β j : Fin n → R) := by
    rw [← Columns.build_single A]
    change Columns.build A (Matrix.GeneralLinearGroup.map _ _) _ = _
    rw [← one_mul (Matrix.GeneralLinearGroup.map _ _), Columns.build_mul_map,
      hg, LinearEquiv.trans_apply, Columns.build_coords]
    simp
  refine ⟨g,fun d => ?_⟩
  rw [Columns.span_eq,Inverts.diagSpan]
  congr 2
  ext j : 1
  rw [Inverts.vec_of_unit _ e,← s]
  ext i
  simp [dial,mul_comm]


lemma boundaries_face (g : a.Bases R) :
    a.Boundaries (Inverts.of_unit e) (fun _ => shore A R n) (quay A (a.face l g t)) := by
  intro f v hv
  unfold quay shore
  rw [face_boundary _ _ _ _ _ _ hv]
  apply Inverts.span_shift_berth _ e
  ext i j
  simp [dial,Matrix.diagonal_apply,Matrix.one_apply]

include H inj

lemma returns_face [IsLocalRing B] (un : ∀ x, IsUnit (π x) → IsUnit x)
    (X : Placements w (Submodule A (Fin n → R)))
    (f : Follows z π X) (hx : a.Returns (Inverts.of_unit e) X)
    (hz : X 0 = fun _ => shore A R n) :
    ∃ g : a.Bases A, X = quay A (a.face l (a.sendBases (algebraMap A R) g) t) := by
  obtain ⟨F,rfl⟩ := hx.exists_assemble H f hz
  have hb := assembled H (Inverts.of_unit e) F
  choose c hc using fun b => (F b).local_split (l b)
  let old : Basis (Fin n) A (shore A R n) :=
    (Pi.basisFun A (Fin n)).map (Columns.coords inj rfl).symm
  choose β hβ using fun b => liftBasis H.surjective un old (c b)
  choose g hg using fun b => exists_keel inj e (β b)
  refine ⟨g, funext fun v => funext fun i => ?_⟩
  revert i v
  rw [forall_comm]
  refine a.vertex_cases ?_ ?_
  · intro i v h
    rw [hb.boundary _ _ h, (a.boundaries_face l e _ _ _ h)]

  · intro p hp v
    let b : a.Block := ⟨p,hp⟩
    refine (hb.split_block a H _ b (β b) (l b) (by rw [hβ,hc]) v).trans ?_
    change _ = Columns.span A (a.face l _ _ (b.val.vertex v) b.val.factor)
    rw [a.face_vertex _ _ _ _ _ (a.exponents_ruler l)]
    change _ = Columns.span A (send _ (g b) * _ * (send _ (g b))⁻¹)
    rw [← map_inv]
    refine Eq.trans ?_ (Columns.span_mul_map ..).symm
    rw [hg]
    refine congrArg _ (funext fun j => ?_)
    have e1 := a.vertex_exp l (a.exponents_ruler l) b v j
    rw [a.boundary_exp _ (a.exponents_ruler l) _ _ (a.boundary_start b.2)] at e1
    exact e1.symm

end OAI.NumberTheory.Langlands.LatticeModifications.Mosaic

