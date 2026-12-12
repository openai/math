module

public import OAI.NumberTheory.Transcendence.Geo.Ideal.Basic
public import OAI.NumberTheory.Transcendence.Geo.Ideal.Sp
public import OAI.NumberTheory.Transcendence.Geo.Point.Local

/-! # Evaluating ideal sheaves at points -/

@[expose] public section
noncomputable section
open CategoryTheory

namespace AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}} {A B R : Type u} [CommRing A] [CommRing B] [CommRing R]

open Scheme IdealSheafData

namespace Sp

lemma stalk_ideal (I : Ideal R) (x : Sp R) :
    (ideal I).stalk x = I.map ((Sp R).ptOs x).toRingHom := by
  let U : (Sp R).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  have e : (ideal I).ideal U = I.map global.toRingHom := by
    rw [ideal_eq]
    exact (equivOfIsAffine.apply_symm_apply (I.comap global.symm)).trans
      (Ideal.map_comap_of_equiv global).symm
  rw [← map_germOs_ideal _ U x trivial, e, Ideal.map_map]
  exact congrArg (fun φ : R →+* _ ↦ I.map φ)
    (RingHom.ext fun r ↦ (raw_eq_germ r x).symm.trans (raw_apply r x))

lemma ideal_injective : Function.Injective (ideal (A := A)) :=
  ideal.injective

lemma ideal_bot : ideal (⊥ : Ideal A) = ⊥ :=
  map_bot ideal.toOrderIso

lemma ideal_top : ideal (⊤ : Ideal A) = ⊤ :=
  map_top ideal.toOrderIso

end Sp

namespace Scheme.IdealSheafData

/-- Evaluation (pullback) at an affine point. -/
def eval (I : X.IdealSheafData) (a : X.pt A) : Ideal A :=
  Sp.ideal.symm (I.comap a.hom)

variable (I J : X.IdealSheafData)

lemma ideal_eval (a : X.pt A) : Sp.ideal (I.eval a) = I.comap a.hom :=
  Sp.ideal.apply_symm_apply _

lemma eval_pt (f : Y ⟶ X) (a : Y.pt A) :
    I.eval (f.pt a) = (I.comap f).eval a := by
  apply Sp.ideal_injective
  rw [ideal_eval, ideal_eval, pt.hom_pt, comap_comp]

lemma eval_map (a : X.pt A) (φ : A →+* B) :
    I.eval (a.map φ) = (I.eval a).map φ := by
  apply Sp.ideal_injective
  rw [ideal_eval, ← Sp.comap_ideal, ideal_eval, pt.hom_map, comap_comp]

lemma _root_.AlgebraicGeometry.Sp.eval_ideal (K : Ideal R) (a : (Sp R).pt A) :
    (Sp.ideal K).eval a = K.map a.toRingHom := by
  apply Sp.ideal_injective
  rw [ideal_eval, ← Sp.comap_ideal]
  congr 1
  exact (congrArg pt.hom (Sp.pt_toRingHom a)).symm

lemma eval_mono {I J : X.IdealSheafData} (h : I ≤ J) (a : X.pt A) :
    I.eval a ≤ J.eval a :=
  Sp.ideal.symm.toOrderIso.monotone (comap_mono _ h)

lemma eval_sup (a : X.pt A) : (I ⊔ J).eval a = I.eval a ⊔ J.eval a := by
  unfold eval
  rw [comap_sup]
  exact map_sup Sp.ideal.symm.toOrderIso ..

lemma eval_mul (a : X.pt A) : (I * J).eval a = I.eval a * J.eval a := by
  unfold eval
  rw [comap_mul, map_mul]

lemma eval_bot (a : X.pt A) : (⊥ : X.IdealSheafData).eval a = ⊥ :=
  Sp.ideal_injective (by rw [ideal_eval, Sp.ideal_bot, comap_bot])

lemma eval_top (a : X.pt A) : (⊤ : X.IdealSheafData).eval a = ⊤ := by
  exact Sp.ideal_injective (by rw [ideal_eval, Sp.ideal_top, comap_top])

lemma eval_pow (a : X.pt A) (n : ℕ) : (I ^ n).eval a = I.eval a ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, one_eq_top, Ideal.one_eq_top]; exact eval_top a
  | succ n ih => rw [pow_succ, pow_succ, eval_mul, ih]

lemma eval_iSup {ι : Sort*} (K : ι → X.IdealSheafData) (a : X.pt A) :
    (iSup K).eval a = ⨆ i, (K i).eval a := by
  rw [eval, (map_gc a.hom).l_iSup]
  exact Sp.ideal.symm.toOrderIso.map_iSup _

lemma eval_eq_bot_iff (a : X.pt A) : I.eval a = ⊥ ↔ I ≤ a.hom.ker := by
  rw [← Sp.ideal_injective.eq_iff, ideal_eval, Sp.ideal_bot,
    ← le_bot_iff, ← le_map_iff_comap_le, map_bot]

lemma eval_ker_eq_bot_iff (i : Y ⟶ X) [IsClosedImmersion i] (a : X.pt A) :
    i.ker.eval a = ⊥ ↔ ∃ b : Y.pt A, i.pt b = a := by
  rw [eval_eq_bot_iff]
  refine ⟨fun h ↦ ⟨⟨IsClosedImmersion.lift i _ h⟩,pt.ext (IsClosedImmersion.lift_fac ..)⟩, ?_⟩
  rintro ⟨b,rfl⟩
  rw [pt.hom_pt, Hom.ker_comp]
  exact (map_bot i).ge.trans ((map_gc i).monotone_u bot_le)

lemma eval_eq_bot_iff_exists (a : X.pt A) :
    I.eval a = ⊥ ↔ ∃ b, I.subschemeι.pt b = a := by
  rw [← eval_ker_eq_bot_iff, ker_subschemeι]

variable [IsLocalRing A]

lemma eval_eq (a : X.pt A) :
    I.eval a = (I.stalk a.support).map a.evalOs := by
  let b := Sp.pt (RingHom.id A)
  have e : a = a.hom.pt b := a.pt_hom_id.symm
  conv_rhs => rw [e, pt.evalOs_pt]
  change _ = (I.stalk (a.hom b.support)).map (b.evalOs.comp (a.hom.mapOs b.support))
  rw [← Ideal.map_map, ← stalk_comap, ← ideal_eval, Sp.stalk_ideal, Ideal.map_map]
  have : b.evalOs.comp ((Sp A).ptOs b.support).toRingHom = RingHom.id A := by
    rw [← Sp.toRingHom_map, b.ptOs_map_evalOs]
    exact Sp.toRingHom_pt _
  rw [this, Ideal.map_id]

lemma eval_eq' (a : X.pt A) (x : X) (h : a.support = x) :
    I.eval a = (I.stalk x).map (a.evalOs' x h) := by
  subst x
  exact eval_eq ..

@[simp]
lemma eval_ptOs (x : X) : I.eval (X.ptOs x) = I.stalk x := by
  rw [eval_eq' _ _ x (pt.support_ptOs x), pt.evalOs'_ptOs, Ideal.map_id]

lemma eval_ne_top_iff (a : X.pt A) :
    I.eval a ≠ ⊤ ↔ a.support ∈ I.support := by
  let x : Sp A := IsLocalRing.closedPoint A
  have : a.support ∈ I.support ↔
      x ∈ (I.comap a.hom).support := by
    rw [support_comap]; rfl
  rw [this, ← ideal_eval, Sp.mem_support_ideal]
  exact ⟨IsLocalRing.le_maximalIdeal, fun h => ne_top_of_le_ne_top x.isPrime.ne_top h⟩

end Scheme.IdealSheafData

end AlgebraicGeometry
