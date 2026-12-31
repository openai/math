module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Meridian.Normalize
public import OAI.ArithmeticGeometry.Langlands.AlgHeckeChar.ArchPower
public import OAI.NumberTheory.Langlands.AdeleSplit
import OAI.NumberTheory.Langlands.LocalWeil.ClassArch

/-!
# Characters by a Gaussian pin

The coordinate is an algebraic Hecke character of type (1,0). Also build the
p-adic algebraic Hecke characters of type (a,b) from the same pin for explicit
finite-place matching.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Meridian

open ArithmeticGeometry.Langlands Langlands

attribute [local instance] prime5

open _root_.NumberField Langlands.LocalWeil Classical
open scoped ComplexConjugate NNReal

variable {F : Type} [Field F] [NumberField F]

namespace Pin

open Analysis.Langlands

variable (P : Pin F)

section algebraic

variable {A : Type} [Field A] [CharZero A] (s t : F →+* A) (a b : ℤ)

/-- Algebraic Hecke character associated to `k` via the pin. -/
def apply (k : (F →+* A) → ℤ) : AlgHeckeChar F A where
  label := k
  φ := (labelPower k).comp P.pi
  principal x := by rw [MonoidHom.comp_apply, P.principal, map_inv]
  smooth := by
    filter_upwards [P.smooth] with x hx
    rw [MonoidHom.comp_apply,hx,map_one]

/-- Signature `a` at `s` plus `b` at `t`. -/
def pair : AlgHeckeChar F A :=
  P.apply (fun u => (if s = u then a else 0) + (if t = u then b else 0))

lemma nonneg_pair (ha : 0 ≤ a) (hb : 0 ≤ b) (u) : 0 ≤ (P.pair s t a b).label u := by
  simp only [pair,apply]; split_ifs <;> omega

lemma φ_pair (x : Idele F) :
    ((P.pair s t a b).φ x : A) = s (P.pi x) ^ a * t (P.pi x) ^ b := by
  simp only [pair,apply, MonoidHom.comp_apply,labelPower_val]
  have ne (u : F →+* A) : u (P.pi x) ≠ 0 := (map_ne_zero u).mpr (Units.ne_zero _)
  simp_rw [zpow_add₀ (ne _)]
  rw [Finset.prod_mul_distrib]
  simp [iteZPow]
where
  iteZPow (x : A) (p : Prop) [Decidable p] (k : ℤ) :
      x ^ (if p then k else 0) = if p then x ^ k else (1 : A) := by split <;> simp

end algebraic

variable (v : InfinitePlace F)

/-- Complex coordinate. -/
def coord : HeckeChar F :=
  (P.pair v.oriented v.oriented 1 0).hecke

lemma coord_fin (w : FinPlace F) (x : w.Compˣ) :
    (P.coord v (IdeleClass.single w.toPlace x) : ℂ) =
      v.oriented (P.pi (Idele.single w.toPlace x)) := by
  change ((P.pair ..).hecke.localComponent _ _ : ℂ) = _
  rw [AlgHeckeChar.hecke_fin, φ_pair, zpow_zero,mul_one,zpow_one]

lemma coord_arch (hv : ¬v.IsReal) (x : ℂˣ) :
    (P.coord v (IdeleClass.single v.toPlace (classGeom _ (ofComplex v.Comp x))) : ℂ) =
      x := by
  change ((P.pair ..).hecke.localComponent _ _ : ℂ) = _
  rw [AlgHeckeChar.hecke_axis]
  simp [pair,apply, Ne.symm (v.oriented_conj.not.mpr hv)]


lemma coord_split (D : District F) (t : Multiplicative ℝ) :
    (P.coord v (IdeleClass.sectionTime F t) : ℂ) = Real.exp (-t.toAdd / 2) := by
  have := D.quad.2
  have all (w : InfinitePlace F) : v = w := by
    have hw := Finset.mem_univ w.embedding
    rw [D.two v.embedding, Finset.mem_insert, Finset.mem_singleton] at hw
    rw [← v.mk_embedding, ← w.mk_embedding, InfinitePlace.mk_eq_iff]
    exact hw.imp Eq.symm Eq.symm
  have hv := InfinitePlace.not_isReal_iff_isComplex.mpr (IsTotallyComplex.isComplex v)
  have deg : absDegree v.Comp = 2 :=
    v.absDegree_comp.trans (IsTotallyComplex.mult_eq _)
  have univ : Finset.univ = {v} := by ext; simp [← all]
  have ad : Idele.archDegree F = 2 := by rw [Idele.archDegree,univ,Finset.sum_singleton,deg]
  rw [← IdeleClass.mk_sectionTime,Idele.sectionTime_apply,Idele.split_apply',
    Idele.archScalar_apply,univ, Finset.prod_singleton, IdeleClass.mk_single,ad]
  let x : ℂˣ := Units.mk0 (Real.exp (-t.toAdd / 2) : ℝ) (by simp)
  have emb : (archEmb v.Comp).comp (algebraMap ℝ _) = Complex.ofRealHom :=
    ringHom_eq_of_rat_dense Rat.denseRange_cast _ _
      ((continuous_archEmb _).comp (isometry_algebraMap _ _).continuous)
      Complex.continuous_ofReal
  rw [show Idele.scalarAt v _ = classGeom _ (ofComplex v.Comp x) from ?_, P.coord_arch v hv x]
  · rfl
  apply Units.ext
  apply (archEmb v.Comp).injective
  rw [archEmb_classGeom_complex deg, Idele.scalarAt_val, ← RingHom.comp_apply, emb]
  simp [x,rpowHom_val,coe_negLogEquiv_symm_apply, Real.rpow_def_of_pos (Real.exp_pos _),
    div_eq_mul_inv]

end Pin
namespace District
open NumberField.IsCMField

variable (D : District F) (P : Pin F)
  {A : Type} [Field A] [CharZero A] (i : ℚ_[5] →+* A)

/-- CM conjugation. -/
def cc : F →+* F :=
  letI := D.quad.cmField
  (complexConj F).toRingEquiv.toRingHom

lemma cc_embed (τ : F →+* ℂ) (x : F) : τ (D.cc x) = conj (τ x) := by
  have := D.quad.cmField
  exact complexEmbedding_complexConj F τ x

/-- The 5-adic comparison character. -/
def compare (a b : ℕ) : AlgHeckeChar F A :=
  P.pair (i.comp D.loc) ((i.comp D.loc).comp D.cc) a b

lemma nonneg_compare (a b) (u) : 0 ≤ (D.compare P i a b).label u :=
  P.nonneg_pair _ _ _ _ (by positivity) (by positivity) _

/-- 5-adic Gaussian embedding from the orientation. -/
def evaluate (τ : F →+* ℂ) : GaussianInt →+* ℤ_[5] :=
  D.pad.comp (D.gaussian τ).toRingHom

lemma compare_match (v : InfinitePlace F) (δ : ℂ →+* ℂ)
    (a b : ℕ) (w : FinPlace F) (x : w.Compˣ) (h : 1 ≤ ‖x.val‖) :
    let z := δ (P.coord v (IdeleClass.single w.toPlace x))
    ∃ m : GaussianInt, (m : ℂ) = z ^ a * conj z ^ b ∧
      i (D.evaluate (δ.comp v.oriented) m) =
        ((D.compare P i a b).φ (Idele.single w.toPlace x) : A) := by
  obtain ⟨y,hy⟩ := P.integral (Idele.single w.toPlace x) (by
    intro v
    by_cases e : v = w
    · subst v
      rwa [Idele.single_same]
    · rw [Idele.single_of_ne (mt Place.finite.inj e)]
      simp)
  rw [P.coord_fin, ← hy]
  let τ := δ.comp v.oriented
  let mm := y ^ a * (RingOfIntegers.mapRingHom D.cc y) ^ b
  obtain ⟨m,hm⟩ := (D.gaussian τ).surjective mm
  refine ⟨m,?_,?_⟩
  · rw [← D.embed_gaussian τ,hm]
    change τ ((y : F) ^ a * D.cc y ^ b) = _
    rw [map_mul,map_pow,map_pow,D.cc_embed]
    rfl
  · rw [compare,P.φ_pair,zpow_natCast,zpow_natCast,← hy]
    change (i.comp D.loc) (D.gaussian τ m) = _
    rw [hm]
    change (i.comp D.loc) ((y : F) ^ a * D.cc y ^ b) = _
    rw [map_mul,map_pow,map_pow]
    rfl

end District
end OAI.NumberTheory.Langlands.GaloisReciprocity.Meridian
