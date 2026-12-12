module

public import OAI.NumberTheory.Transcendence.Deep.Et.Along
public import OAI.NumberTheory.Transcendence.Arith.Galois

/-!
# Geometric integral étale cohomology (Cell wrappers)

Use `qbar` as algebraic closure via an embedding.
`Cell.geomETZ`, `Cell.geomETZpull`, and transport `Cell.geomETZconj`
along Galois elements (including the case of Galois over our field).
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Cell
open Along Deep

variable {k : Type} [Field k] (X : Cell (SchFT k)) {s t u : k →+* qbar}

section

variable (σ : GQ) (h : ∀ a, σ (s a) = t a)

include h in
lemma geom_comp :
    Sp.map σ.toAlgHom.toRingHom ≫ Sp.map s = Sp.map t := by
  rw [← Sp.map_comp]
  exact congrArg Sp.map (RingHom.ext h)

/-- Transport on geometric Cells along a Galois element. -/
def geomAlong : Along (X.bch (Sp.map t)) (X.bch (Sp.map s))
    (Sp.map σ.toAlgHom.toRingHom) :=
  (X.isCart_bc (Sp.map s)).lift (X.bc (Sp.map t)) _ (geom_comp σ h)

lemma isCart_geomAlong : (X.geomAlong σ h).IsCart :=
  (X.isCart_bc _).isCart_lift (X.isCart_bc _) _ _

lemma geomAlong_comp :
    (X.geomAlong σ h).comp' (X.bc (Sp.map s)) _ (geom_comp σ h) =
      X.bc (Sp.map t) :=
  (X.isCart_bc _).lift_comp' ..

@[reassoc] lemma geomAlong_base :
    (X.geomAlong σ h).base ≫ (X.bc (Sp.map s)).base =
      (X.bc (Sp.map t)).base :=
  (X.isCart_bc _).lift_base ..

set_option maxHeartbeats 1600000 in
lemma geomAlong_one :
    (X.geomAlong 1 (fun _ => rfl : ∀ a, (1 : GQ) (s a) = s a)).cast
      (u := Sp.map (1 : GQ).toAlgHom.toRingHom) Sp.map_id =
      Along.id _ :=
  (X.isCart_bc (Sp.map s)).hom_ext (by
    erw [cast_base, geomAlong_base]
    simp)

lemma geomAlong_mul (τ : GQ) (h' : ∀ a, τ (u a) = s a) :
    (X.geomAlong (σ * τ) (fun a => (congrArg σ (h' a)).trans (h a))) =
      (X.geomAlong σ h).comp' (X.geomAlong τ h')
        (Sp.map (σ * τ).toAlgHom.toRingHom) (Sp.map_comp _ _).symm :=
  (X.isCart_bc (Sp.map u)).hom_ext (by
    let a := X.geomAlong σ h
    let b := X.geomAlong τ h'
    let w := Sp.map (σ * τ).toAlgHom.toRingHom
    have e := (Sp.map_comp σ.toAlgHom.toRingHom τ.toAlgHom.toRingHom).symm
    have ha := X.geomAlong_base σ h
    have hb := X.geomAlong_base τ h'
    calc
      _ = (X.bc (Sp.map t)).base := X.geomAlong_base (σ * τ) _
      _ = a.base ≫ (X.bc (Sp.map s)).base := ha.symm
      _ = a.base ≫ (b.base ≫ (X.bc (Sp.map u)).base) :=
        congrArg (fun f => a.base ≫ f) hb.symm
      _ = (a.base ≫ b.base) ≫ (X.bc (Sp.map u)).base := (Category.assoc ..).symm
      _ = _ := congrArg (fun f => f ≫ (X.bc (Sp.map u)).base) (Along.comp'_base a b w e).symm)

lemma comm_geomAlong {X Y : Cell (SchFT k)} (a : X ⟶ Y) :
    (X.geomAlong σ h).Comm (Y.geomAlong σ h) (bchMap (Sp.map t) a) (bchMap (Sp.map s) a) :=
  (Y.isCart_bc (Sp.map s)).hom_ext (by
    rw [lcomp_base, Category.assoc, geomAlong_base, (comm_bc _ a).base,
      rcomp_base, Category.assoc, (comm_bc _ a).base, geomAlong_base_assoc])

lemma comm_geomAlong_shift (d : ℤ) :
    ((X.geomAlong σ h).shift d).Comm ((X.shift d).geomAlong σ h)
      (X.mapShiftIso (SFT.baseChangeFunctor (Sp.map t)) d).inv
      (X.mapShiftIso (SFT.baseChangeFunctor (Sp.map s)) d).inv :=
  ((X.shift d).isCart_bc (Sp.map s)).hom_ext (by
    rw [lcomp_base, Category.assoc, geomAlong_base, ← lcomp_base, ← shift_bc,
      rcomp_base, Category.assoc, ← lcomp_base, ← shift_bc, ← comp'_base _ _ _ (geom_comp σ h),
      ← shift_comp', geomAlong_comp])

end

/-- Integral adic cohomology on the Cell over the algebraic closure. -/
abbrev geomETZ (s : k →+* qbar) (p : ℕ) [Fact p.Prime] (i : ℤ) :=
  (X.bch (Sp.map s)).ETZ p i

/-- Pullback. -/
def geomETZpull {X Y : Cell (SchFT k)} (s : k →+* qbar) (p : ℕ) [Fact p.Prime] (i : ℤ)
    (a : X ⟶ Y) : Y.geomETZ s p i →ₗ[ℤ_[p]] X.geomETZ s p i :=
  pullETZX (SFT.forget _) p i (bchMap (Sp.map s) a)

/-- Galois transport (including Galois action). -/
def geomETZconj (σ : GQ) (h : ∀ a, σ (s a) = t a) (p : ℕ) [Fact p.Prime] (i : ℤ) :
    X.geomETZ s p i →ₗ[ℤ_[p]] X.geomETZ t p i :=
  (X.geomAlong σ h).pullETZ p i

/-- Shift comparison. -/
def geomETZshift (s : k →+* qbar) (p : ℕ) [Fact p.Prime] {i j d : ℤ} (h : d + j = i) :
    (X.shift d).geomETZ s p i ≃ₗ[ℤ_[p]] X.geomETZ s p j :=
  (LinearEquiv.ofBijective _
    (pullETZX_bijective_of_isIso (SFT.forget _) p i
      (X.mapShiftIso (SFT.baseChangeFunctor (Sp.map s)) d).inv)).trans
    ((X.bch (Sp.map s)).shiftETZX (SFT.forget _) p h)

variable (p : ℕ) [Fact p.Prime] (i : ℤ)

lemma geomETZpull_id :
    geomETZpull s p i (𝟙 X) = LinearMap.id := by simp [geomETZpull, bchMap]

lemma geomETZpull_comp {X Y Z : Cell (SchFT k)} (a : X ⟶ Y) (b : Y ⟶ Z) :
    geomETZpull s p i (a ≫ b) = geomETZpull s p i a ∘ₗ geomETZpull s p i b := by
  simp [geomETZpull, bchMap]

lemma geomETZconj_one :
    X.geomETZconj 1 (s := s) (t := s) (fun _ => rfl) p i = LinearMap.id := by
  let f := X.geomAlong 1 (s := s) (t := s) (fun _ => rfl)
  let A := X.bch (Sp.map s)
  change (f.pullEtTower p i).lim = _
  have h := congrArg (fun g : Along A A (𝟙 _) => g.pullEtTower p i) (X.geomAlong_one (s := s))
  exact congrArg ATower.Hom.lim
    ((Along.pullEtTower_cast p i f Sp.map_id).symm.trans (h.trans (Along.pullEtTower_id p i)))

variable (σ : GQ) (h : ∀ a, σ (s a) = t a)

lemma geomETZconj_mul (τ : GQ) (h' : ∀ a, τ (u a) = s a) :
    X.geomETZconj (σ * τ) (fun a => (congrArg σ (h' a)).trans (h a)) p i =
      X.geomETZconj σ h p i ∘ₗ X.geomETZconj τ h' p i := by
  simp only [geomETZconj, Along.pullETZ, geomAlong_mul X σ h τ h']
  erw [Along.pullEtTower_comp' p i (X.geomAlong σ h) (X.geomAlong τ h') (Sp.map_comp _ _).symm]
  exact ATower.Hom.comp_lim _ _

lemma geomETZconj_bijective : Function.Bijective (X.geomETZconj σ h p i) := by
  let : IsIso (Sp.map σ.toAlgHom.toRingHom) :=
    ⟨Sp.map (σ⁻¹).toAlgHom.toRingHom,
      by rw [← Sp.map_comp, ← Sp.map_id]; exact congrArg Sp.map (RingHom.ext σ.apply_symm_apply),
      by rw [← Sp.map_comp, ← Sp.map_id]; exact congrArg Sp.map (RingHom.ext σ.symm_apply_apply)⟩
  exact (X.isCart_geomAlong σ h).bijective_pullETZ p i

lemma geomETZpull_conj {X Y : Cell (SchFT k)} (a : X ⟶ Y) (x) :
    geomETZpull t p i a (Y.geomETZconj σ h p i x) =
      X.geomETZconj σ h p i (geomETZpull s p i a x) := by
  have e := congrArg ATower.Hom.lim ((comm_geomAlong σ h a).pullEtTower p i)
  simp only [ATower.Hom.comp_lim] at e
  exact DFunLike.congr_fun e x

variable {i} {d j : ℤ}

lemma geomETZshift_apply (s : k →+* qbar) (e : d + j = i) (x) :
    X.geomETZshift s p e x =
      (X.bch (Sp.map s)).shiftETZX (SFT.forget _) p e
        (pullETZX (SFT.forget _) p i
          (X.mapShiftIso (SFT.baseChangeFunctor (Sp.map s)) d).inv x) := rfl

lemma geomETZshift_conj (e : d + j = i) (x) :
    X.geomETZshift t p e ((X.shift d).geomETZconj σ h p i x) =
      X.geomETZconj σ h p j (X.geomETZshift s p e x) := by
  have h₁ := congrArg ATower.Hom.lim ((X.comm_geomAlong_shift σ h d).pullEtTower p i)
  have h₂ := congrArg ATower.Hom.lim ((X.geomAlong σ h).shiftEtTowerX_pullEtTower p e)
  simp only [ATower.Hom.comp_lim] at h₁ h₂
  simp only [geomETZshift_apply, geomETZconj, shiftETZX_apply, pullETZX, pullETZ]
  rw [← LinearMap.comp_apply (x := x), h₁, LinearMap.comp_apply]
  exact DFunLike.congr_fun h₂ _

end OAI.NumberTheory.Transcendence.Cell
