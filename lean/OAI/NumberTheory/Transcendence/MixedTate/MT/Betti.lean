module

public import OAI.NumberTheory.Transcendence.MixedTate.DA.Localization
public import OAI.NumberTheory.Transcendence.Geo.Betti.Wrapper
public import OAI.NumberTheory.Transcendence.Lefschetz.HBFinite
public import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Betti cohomology on geometric motives

`DAgm.HB`, `pullB`. Assembly input `BettiDescent` says rational Betti cohomology of cells sends
motivic weak equivalences to isomorphisms. Here and below rational means coefficients
in any field of characteristic zero, in particular `ℚ` and `ℂ`. We give definitions
assuming only field, for convenience; all uses are in characteristic zero.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.DAgm

variable {k : Type} [Field k] (s : k →+* ℂ) {M N P : DAgm k}
variable {A B : Cell (SmFT k)}

/-- Underlying cell in schemes of finite type; not functorial. -/
abbrev stripped (M : DAgm k) : Cell (SchFT k) := M.cell.map (SmFT.forget k)

lemma stripped_Q (A) : ((Q k).obj A).stripped = A.map (SmFT.forget k) := rfl

abbrev HB (M : DAgm k) (s : k →+* ℂ) (R : Type) [AddCommGroup R] (i : ℤ) : AddCommGrpCat.{0} :=
  M.stripped.HB (Sp.pt s) R i

class BettiDescent : Prop where
  inverts {k : Type} [Field k] (s : k →+* ℂ) (R : Type) [Field R] [CharZero R] (i : ℤ)
    {A B : Cell (SmFT k)} (f : A ⟶ B) (h : W k f) :
    Function.Bijective (Cell.pullB (Sp.pt s) R i (Cell.mapMap (SmFT.forget k) f))

variable (R : Type) [Field R]

@[implicit_reducible] def hbCells (i : ℤ) : (Cell (SmFT k))ᵒᵖ ⥤ ModuleCat.{0} R where
  obj A := ModuleCat.of R (((Q k).obj A.unop).HB s R i)
  map f := ModuleCat.ofHom (Cell.pullB (Sp.pt s) R i (Cell.mapMap (SmFT.forget k) f.unop))
  map_id A := by
    erw [unop_id, Cell.mapMap_id, Cell.pullB, Cell.pullS_id]; rfl
  map_comp f g := by
    simp only [unop_comp, Cell.mapMap_comp, Cell.pullB, Cell.pullS_comp]
    rfl

open Classical in
/-- Pullback on Betti cohomology of motives (use in characteristic zero). -/
@[irreducible] def pullB (i : ℤ) (f : M ⟶ N) : N.HB s R i →ₗ[R] M.HB s R i :=
  if h : ∀ ⦃A B⦄ (u : A ⟶ B), W k u → IsIso ((hbCells s R i).map u.op)
  then ((liftOp (hbCells s R i) h).map f.op).hom
  else 0

section
variable [CharZero R] [BettiDescent]

private lemma hbCells_inv (i : ℤ) ⦃A B⦄ (u : A ⟶ B) (h : W k u) :
    IsIso ((hbCells s R i).map u.op) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr (BettiDescent.inverts s R i u h)

private lemma pullB_eq (i : ℤ) (f : M ⟶ N) :
    pullB s R i f =
      ((liftOp (hbCells s R i) (hbCells_inv s R i)).map f.op).hom := by
  rw [pullB, dite_eq_left (hbCells_inv s R i)]

section
variable (i : ℤ)

lemma pullB_Q (f : A ⟶ B) :
    pullB s R i ((Q k).map f) =
      Cell.pullB (Sp.pt s) R i (Cell.mapMap (SmFT.forget k) f) := by
  rw [pullB_eq, liftOp_map]; rfl

@[simp] lemma pullB_id : pullB s R i (𝟙 M) = LinearMap.id := by
  rw [pullB_eq, op_id, CategoryTheory.Functor.map_id]; rfl

lemma pullB_comp (f : M ⟶ N) (g : N ⟶ P) :
    pullB s R i (f ≫ g) = pullB s R i f ∘ₗ pullB s R i g := by
  rw [pullB_eq, pullB_eq, pullB_eq, op_comp, Functor.map_comp]; rfl

lemma pullB_comp_apply (f : M ⟶ N) (g : N ⟶ P) (x) :
    pullB s R i (f ≫ g) x = pullB s R i f (pullB s R i g x) := by rw [pullB_comp]; rfl

def pullBIso (e : M ≅ N) : N.HB s R i ≃ₗ[R] M.HB s R i :=
  .ofLinearMap (pullB s R i e.hom) (pullB s R i e.inv)
    (by rw [← pullB_comp, e.hom_inv_id, pullB_id])
    (by rw [← pullB_comp, e.inv_hom_id, pullB_id])

lemma pullBIso_apply (e : M ≅ N) (x) : pullBIso s R i e x = pullB s R i e.hom x := rfl
lemma pullBIso_symm_apply (e : M ≅ N) (x) : (pullBIso s R i e).symm x = pullB s R i e.inv x := rfl

@[simp] lemma pullB_hom_inv (e : M ≅ N) (x) :
    pullB s R i e.hom (pullB s R i e.inv x) = x :=
  (pullBIso s R i e).apply_symm_apply _
@[simp] lemma pullB_inv_hom (e : M ≅ N) (x) :
    pullB s R i e.inv (pullB s R i e.hom x) = x :=
  (pullBIso s R i e).symm_apply_apply _

lemma pullB_bijective (f : M ⟶ N) [IsIso f] : Function.Bijective (pullB s R i f) :=
  (pullBIso s R i (asIso f)).bijective

@[implicit_reducible] def hbFunctor : (DAgm k)ᵒᵖ ⥤ ModuleCat R where
  obj M := ModuleCat.of R (M.unop.HB s R i)
  map f := ModuleCat.ofHom (pullB s R i f.unop)
  map_id M := by rw [unop_id, pullB_id]; rfl
  map_comp f g := by rw [unop_comp, pullB_comp]; rfl

end

section

variable {K K' : Type} [Field K] [Field K']

/-- To prove naturality of a map between Betti cohomology functors on motives,
it suffices to prove naturality on morphisms in the image of cells.
Useful e.g. for base change or products. -/
lemma pullB_naturality (F : DAgm k ⥤ DAgm K) (G : DAgm k ⥤ DAgm K')
    (u : K →+* ℂ) (R : Type) [Field R] [CharZero R] (i : ℤ)
    (v : K' →+* ℂ) (S : Type) [Field S] [CharZero S] (j : ℤ)
    (a : ∀ M, (F.obj M).HB u R i → (G.obj M).HB v S j)
    (h : ∀ ⦃A B⦄ (f : A ⟶ B) x,
      a _ (pullB u R i (F.map ((Q k).map f)) x) =
        pullB v S j (G.map ((Q k).map f)) (a _ x))
    (f : M ⟶ N) (x) :
    a M (pullB u R i (F.map f) x) = pullB v S j (G.map f) (a N x) := by
  let L := F.op ⋙ hbFunctor u R i ⋙ forget (ModuleCat R)
  let R' := G.op ⋙ hbFunctor v S j ⋙ forget (ModuleCat S)
  have H := naturalityOp L R' (fun M => TypeCat.ofHom (a M))
    (fun _ _ f => ConcreteCategory.hom_ext _ _ (h f)) f
  exact ConcreteCategory.congr_hom H x

end

section
variable (S : Type) [Field S] [CharZero S]

lemma pullB_end {i} (a : ∀ M : DAgm k, M.HB s R i → M.HB s S i)
    (h : ∀ ⦃A B : Cell (SmFT k)⦄ (f : A ⟶ B) x,
      a ((Q k).obj A) (Cell.pullB (Sp.pt s) R i (Cell.mapMap (SmFT.forget k) f) x) =
        Cell.pullB (Sp.pt s) S i (Cell.mapMap (SmFT.forget k) f) (a ((Q k).obj B) x))
    (f : M ⟶ N) (x) :
    a M (pullB s R i f x) = pullB s S i f (a N x) :=
  pullB_naturality (𝟭 _) (𝟭 _) s R i s S i a
    (fun A B f x => by
      dsimp only [Functor.id_map, Functor.id_obj]; rw [pullB_Q, pullB_Q]; exact h f x) f x

abbrev castB (M : DAgm k) (s : k →+* ℂ) (i : ℤ) (R S : Type) [CommRing R] [CommRing S] [Algebra R S] :
    M.HB s R i →ₗ[R] M.HB s S i := M.stripped.castB (Sp.pt s) i R S

lemma castB_pullB [Algebra R S] (i) (f : M ⟶ N) (x) :
    M.castB s i R S (pullB s R i f x) = pullB s S i f (N.castB s i R S x) :=
  pullB_end s R S (fun M => M.castB s i R S)
    (fun _ _ _ x => Cell.postS_pullS _ _ (algebraMap R S).toAddMonoidHom _ x) f x

end

end

section

/-! ### Bridges from cellwise cohomology -/

variable {X Y : Cell (SchFT k)}

/-- Given an identification of the underlying cell, identify Betti cohomology.
This is useful e.g. with `Cell.mapSingleIso`, `Cell.mapPairIso`. -/
def stripB (M : DAgm k) (s : k →+* ℂ) (R : Type) [Ring R] (i : ℤ)
    (e : M.stripped ≅ X) :
    M.HB s R i ≃ₗ[R] X.HB (Sp.pt s) R i :=
  Cell.pullBIso (Sp.pt s) R i e.symm

lemma stripB_apply (i) (e : M.stripped ≅ X) (x) :
    M.stripB s R i e x = Cell.pullB (Sp.pt s) R i e.inv x := rfl

lemma stripB_symm_apply (i) (e : M.stripped ≅ X) (x) :
    (M.stripB s R i e).symm x = Cell.pullB (Sp.pt s) R i e.hom x := rfl

lemma stripB_castB (i) (S : Type) [CommRing S] [Algebra R S] (e : M.stripped ≅ X) (x) :
    M.stripB s S i e (M.castB s i R S x) =
      X.castB (Sp.pt s) i R S (M.stripB s R i e x) :=
  (Cell.postS_pullS _ _ (algebraMap R S).toAddMonoidHom e.inv x).symm

variable [CharZero R] [BettiDescent]

lemma stripB_pullB (i) (f : A ⟶ B) (g : X ⟶ Y)
    (a : ((Q k).obj A).stripped ≅ X) (b : ((Q k).obj B).stripped ≅ Y)
    (h : Cell.mapMap (SmFT.forget k) f ≫ b.hom = a.hom ≫ g) (x) :
    ((Q k).obj A).stripB s R i a (pullB s R i ((Q k).map f) x) =
      Cell.pullB (Sp.pt s) R i g (((Q k).obj B).stripB s R i b x) := by
  have h' : a.inv ≫ Cell.mapMap (SmFT.forget k) f = g ≫ b.inv := by
    rw [← cancel_mono b.hom, Category.assoc, Category.assoc, h, a.inv_hom_id_assoc, b.inv_hom_id, Category.comp_id]
  rw [stripB_apply, stripB_apply, pullB_Q]
  unfold Cell.pullB
  rw [← Cell.pullS_comp_apply, h', Cell.pullS_comp_apply]

end

/-- Cohomology concentrated in degree i. (Not purity of weight.) -/
def PureB (M : DAgm k) (s : k →+* ℂ) (R : Type) [AddCommGroup R] (i : ℤ) : Prop :=
  ∀ j, j ≠ i → Subsingleton (M.HB s R j)

lemma PureB.iso [BettiDescent] {s R i} [Field R] [CharZero R]
    (h : M.PureB s R i) (e : M ≅ N) : N.PureB s R i :=
  fun j hj => have := h j hj; (pullBIso s R j e).injective.subsingleton

lemma subsingleton_HB_cast [Cell.HBFinite] (S : Type) [Field S] [Algebra R S] (i) :
    Subsingleton (M.HB s S i) ↔ Subsingleton (M.HB s R i) := by
  constructor
  · intro
    exact (M.stripped.castB_injective (Sp.pt s) i R S).subsingleton
  intro h
  have z (x : M.HB s S i) : x = 0 := by
    induction x using (M.stripped.isBaseChange_castB (Sp.pt s) i R S).inductionOn with
    | tmul y => rw [Subsingleton.elim y 0, map_zero]
    | smul _ _ ih => rw [ih, smul_zero]
    | add _ _ ih ih' => rw [ih, ih', add_zero]
  exact ⟨fun x y => (z x).trans (z y).symm⟩

lemma pureB_cast [Cell.HBFinite] (S : Type) [Field S] [Algebra R S] (i) :
    M.PureB s S i ↔ M.PureB s R i :=
  forall_congr' fun _ => forall_congr' fun _ => subsingleton_HB_cast s R S _

end OAI.NumberTheory.Transcendence.DAgm
