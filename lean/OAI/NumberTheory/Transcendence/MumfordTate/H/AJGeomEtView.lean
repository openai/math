module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.AJGeomEtale

/-!
# Connecting homomorphism and change of viewpoint

`geomETZδ` and the identification of geometric étale cohomology via
the coefficient functor: `geomETZview`. In particular:

* `geomETZview_pull`, `geomETZview_shift`, `geomETZview_δ`, and
  `geomETZview_conj` (transport given by pullback along scheme maps).
* Thus for singletons this is ordinary adic cohomology of
  the base change, including transport and Galois action:
  see `single_geomETZ`.
* For pairs see also `Cell.cohPairIso` etc. (`MixedTate.Cell.CohOps`):
  explicit natural identification of the coefficientwise complexes
  with relative complexes, compatible connecting map etc.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Cell
open Deep Along

variable {k : Type} [Field k] {X Y : Cell (SchFT k)}
  (s : k →+* qbar) (p : ℕ) [Fact p.Prime] {i j : ℤ}

/-- Connecting homomorphism for geometric étale cohomology.
As in `Cell.coneδ`, sign corresponds to "lift then d". -/
def geomETZδ (f : X ⟶ Y) (e : i+1=j) :
    X.geomETZ s p i →ₗ[ℤ_[p]] (cone f).geomETZ s p j :=
  -(geomETZpull s p j (πCone f) ∘ₗ
    (X.geomETZshift s p ((add_comm 1 i).trans e)).symm.toLinearMap)

lemma geomETZδ_shift (f : X ⟶ Y) (e : i+1=j) (x) :
    geomETZδ s p f e (X.geomETZshift s p ((add_comm 1 i).trans e) x) =
      -geomETZpull s p j (πCone f) x := by simp [geomETZδ]

abbrev geomForget := SFT.baseChangeFunctor (Sp.map s) ⋙ SFT.forget _

variable (X) in
/-- Geometric étale cohomology via the geometric scheme functor. -/
def geomETZview (i : ℤ) : X.geomETZ s p i ≃ₗ[ℤ_[p]] X.ETZX (geomForget s) p i :=
  X.mapETZX (SFT.baseChangeFunctor (Sp.map s)) (SFT.forget _) p i

lemma geomETZview_pull (i : ℤ) (f : X ⟶ Y) (x) :
    X.geomETZview s p i (geomETZpull s p i f x) =
      pullETZX (geomForget s) p i f (Y.geomETZview s p i x) := by
  have h := congrArg ATower.Hom.lim
    (mapEtTowerX_pullEtTowerX (SFT.baseChangeFunctor (Sp.map s)) (SFT.forget _) p i f)
  rw [ATower.Hom.comp_lim, ATower.Hom.comp_lim] at h
  exact DFunLike.congr_fun h x

variable (X) in
lemma geomETZview_shift {d} (e : d+j=i) (x) :
    X.geomETZview s p j (X.geomETZshift s p e x) =
      X.shiftETZX (geomForget s) p e ((X.shift d).geomETZview s p i x) := by
  have h := congrArg ATower.Hom.lim
    (X.shiftEtTowerX_mapEtTowerX (SFT.baseChangeFunctor (Sp.map s)) (SFT.forget _) p e)
  simp only [ATower.Hom.comp_lim] at h
  exact DFunLike.congr_fun h x

lemma geomETZview_δ (f : X ⟶ Y) (e : i+1=j) (x) :
    (cone f).geomETZview s p j (geomETZδ s p f e x) =
      δETZX (geomForget s) p f e (X.geomETZview s p i x) := by
  obtain ⟨x, rfl⟩ := (X.geomETZshift s p ((add_comm 1 i).trans e)).surjective x
  rw [geomETZδ_shift, map_neg, geomETZview_pull, geomETZview_shift]
  have h := congrArg ATower.Hom.lim (δEtTowerX_shiftEtTowerX (geomForget s) p f e)
  rw [ATower.Hom.comp_lim, ATower.Hom.neg_lim] at h
  exact DFunLike.congr_fun h.symm _

section
variable {s} {t : k →+* qbar} (σ : GQ) (h : ∀ a, σ (s a) = t a)

lemma geomETZδ_conj (f : X ⟶ Y) (e : i+1=j) (x) :
    geomETZδ t p f e (X.geomETZconj σ h p i x) =
      (cone f).geomETZconj σ h p j (geomETZδ s p f e x) := by
  obtain ⟨x, rfl⟩ := (X.geomETZshift s p ((add_comm 1 i).trans e)).surjective x
  rw [← geomETZshift_conj, geomETZδ_shift, geomETZδ_shift, geomETZpull_conj, map_neg]

/-- Canonical map from the base change by t to that by s, over σ. -/
def geomCart (V : SchFT k) : SFT.Cart (Sp.map σ.toAlgHom.toRingHom)
    (V.baseChange (Sp.map t)) (V.baseChange (Sp.map s)) where
  hom := (V.cart (Sp.map s)).pb.lift (V.cart (Sp.map t)).hom
    ((V.baseChange (Sp.map t)).π ≫ Sp.map σ.toAlgHom.toRingHom)
    (by rw [Category.assoc, geom_comp σ h, SFT.Cart.over])
  pb := IsPullback.of_right' (by rw [geom_comp σ h]; exact (V.cart (Sp.map t)).pb) _

@[reassoc] lemma geomCart_fac (V : SchFT k) :
    (geomCart σ h V).hom ≫ (V.cart (Sp.map s)).hom =
      (V.cart (Sp.map t)).hom :=
  IsPullback.lift_fst ..

lemma geomCart_comm {U V : SchFT k} (f : U ⟶ V) :
    (geomCart σ h U).Comm (geomCart σ h V) (f.baseChange (Sp.map t)) (f.baseChange (Sp.map s)) :=
  (V.cart (Sp.map s)).pb.hom_ext (by simp [geomCart_fac, geomCart_fac_assoc]) (by simp)

def geomCartNat : SFT.CartNat (Sp.map σ.toAlgHom.toRingHom)
    (SFT.baseChangeFunctor (Sp.map t)) (SFT.baseChangeFunctor (Sp.map s)) where
  app := geomCart σ h
  comm := geomCart_comm σ h

variable (X)

lemma geomAlong_eq : X.geomAlong σ h = X.cartAlong (geomCartNat σ h) := by
  refine (X.isCart_bc (Sp.map s)).hom_ext ?_
  rw [geomAlong_base]
  refine Hom.ext fun i => (bc_base_spot X (Sp.map t) i).compare
    ((cartAlong_base_spot X (geomCartNat σ h) i).comp (bc_base_spot X (Sp.map s) i)) ?_
  simpa using! congrArg FreeAbelianGroup.of (geomCart_fac σ h (X.X i)).symm

lemma geomETZview_conj (i : ℤ) (x) :
    X.geomETZview t p i (X.geomETZconj σ h p i x) =
      X.natETZX p i (geomCartNat σ h).toNat (X.geomETZview s p i x) := by
  rw [geomETZconj, geomAlong_eq]
  have h' := congrArg ATower.Hom.lim
    (mapEtTowerX_pullEtTower_cartAlong p i X (geomCartNat σ h))
  rw [ATower.Hom.comp_lim, ATower.Hom.comp_lim] at h'
  exact DFunLike.congr_fun h' x

end

def single_geomETZ (V : SchFT k) (i : ℤ) :
    (single V).geomETZ s p i ≃ₗ[ℤ_[p]] Et.cohomZ (V.baseChange (Sp.map s)).X p i :=
  ((single V).geomETZview s p i).trans (singleETZX _ p i V)

lemma single_geomETZ_pull (i : ℤ) {U V : SchFT k} (f : U ⟶ V) (x) :
    single_geomETZ s p U i (geomETZpull s p i (singleMap f) x) =
      Et.pullZ p i (f.baseChange (Sp.map s)).hom (single_geomETZ s p V i x) := by
  change singleETZX (geomForget s) p i U
      ((single U).geomETZview s p i (geomETZpull s p i (singleMap f) x)) =
    Et.pullZ p i (f.baseChange (Sp.map s)).hom
      (singleETZX (geomForget s) p i V ((single V).geomETZview s p i x))
  rw [geomETZview_pull]
  have e := congrArg ATower.Hom.lim (singleEtTowerX_pullEtTowerX (geomForget s) p i f)
  rw [ATower.Hom.comp_lim, ATower.Hom.comp_lim] at e
  exact DFunLike.congr_fun e ((single V).geomETZview s p i x)

variable {s} in
lemma single_geomETZ_conj {t} (σ : GQ) (h : ∀ a, σ (s a) = (t : k →+* qbar) a)
    (V : SchFT k) (i : ℤ) (x) :
    single_geomETZ t p V i ((single V).geomETZconj σ h p i x) =
      Et.pullZ p i (geomCart σ h V).hom (single_geomETZ s p V i x) := by
  change singleETZX (geomForget t) p i V
      ((single V).geomETZview t p i ((single V).geomETZconj σ h p i x)) =
    Et.pullZ p i (geomCart σ h V).hom
      (singleETZX (geomForget s) p i V ((single V).geomETZview s p i x))
  rw [geomETZview_conj]
  have e := congrArg ATower.Hom.lim
    (singleEtTowerX_natEtTowerX (geomForget t) p i V (geomCartNat σ h).toNat)
  rw [ATower.Hom.comp_lim, ATower.Hom.comp_lim] at e
  exact DFunLike.congr_fun e ((single V).geomETZview s p i x)

end OAI.NumberTheory.Transcendence.Cell
