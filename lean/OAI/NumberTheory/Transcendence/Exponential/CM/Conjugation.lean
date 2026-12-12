module

public import OAI.NumberTheory.Transcendence.Exponential.CM.Realize
public import OAI.NumberTheory.Transcendence.Exponential.CM.Identity
public import OAI.NumberTheory.Transcendence.Exponential.CM.Obstruction
public import OAI.NumberTheory.Transcendence.Arith.Arch
import OAI.NumberTheory.Transcendence.MixedTate.AV.Lift
import OAI.NumberTheory.Transcendence.MixedTate.AV.BaseChange

/-!
# Conjugation of CM periods

We prove invariance of the period class in holomorphic coordinates
and then use polarization.

Indeed, the lattice description in holomorphic coordinates implies
that multiplication by the ratio of conjugate period to period
(in conjugate coordinates on the target) maps the rational lattice
into the rational lattice of the conjugate variety. Hence this ratio
is algebraic by full faithfulness.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential

open AlgebraicGeometry CategoryTheory NumberField Module AGp
open scoped ComplexConjugate

def conjugation : Sp qbar ⟶ Sp qbar := Sp.map (Arith.conjQ.toAlgHom.toRingHom)

lemma conjugation_pt : conjugation.pt cmPt = cmPt.map conj := by
  simp [conjugation, cmPt]
  congr 1
  ext
  simp

variable [ExpTheory]
variable {A B : AGp (Sp qbar)}

lemma conjugation_lie (c : Cart conjugation B A) :
    ∃ f : A.Lie cmPt →ₗ⋆[ℂ] B.Lie cmPt,
      Function.Injective f ∧
      (∀ v ∈ A.latticeQ cmPt, f v ∈ B.latticeQ cmPt) ∧
      ∀ v, Ray v 0 → Ray (f v) 0 := by
  refine ⟨(c.d conjugation_pt).symm.toLinearMap.comp (A.lieMap conj rfl),
    (c.d conjugation_pt).symm.injective.comp
      (Function.LeftInverse.injective (lieMap_conj_conj rfl)), ?_, ?_⟩
  · intro v hv
    simpa using hv
  · intro v hv
    obtain ⟨w, rfl⟩ := ray_zero_iff.mp hv
    apply ray_zero_iff.mpr
    exact ⟨c.liftLie w, (c.d conjugation_pt).injective (by simp)⟩

variable [HomTheory]

lemma Ray.map_latticeQ (hA : A.AbVar) (hB : B.AbVar)
    (f : A.Lie cmPt →ₗ[ℂ] B.Lie cmPt)
    (h : ∀ v ∈ A.latticeQ cmPt, f v ∈ B.latticeQ cmPt)
    {v a} (hv : Ray v a) : Ray (f v) a := by
  obtain ⟨n, hn, g, hg⟩ := HomTheory.fullQ hA hB f h
  have h := (hv.map_d g).smul (qbar.inv_mem (qbar.natCast_mem n))
  rwa [hg, LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul ℂ,
    inv_smul_smul₀ (Nat.cast_ne_zero.mpr hn.ne')] at h

namespace CMData

variable [UVETheory] {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {D : CMData E}

lemma HasType.conj_value_hol {p : CMType E} (hp : D.HasType p)
    (c : Cart conjugation B D.A) (hB : B.AbVar)
    (x : p) : MClass.conj (D.value x.val) = D.value x.val := by
  classical
  obtain ⟨f, hi, hl, ha⟩ := conjugation_lie c
  choose v hv using fun y : p => D.exists_eigenperiod y.val
  obtain ⟨b, hb, he⟩ := hp.periodCoordinates hv
  let t y := conj (v y) / v y
  let g := b.constr ℂ (fun y => t y • f (b y))
  have hg (y) : g (b y) = t y • f (b y) := by simp [g]
  let π (r : E) := b.equivFun.symm fun y => y.val r * v y
  have hπ (r : E) : g (π r) = f (π (IsCMField.complexConj E r)) := by
    simp only [π, Basis.equivFun_symm_apply, map_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    have hy : y.val (IsCMField.complexConj E r) = conj (y.val r) :=
      DFunLike.congr_fun (star_emb y.val).symm r
    rw [map_smul, hg, smul_smul, show t y = _ from rfl, mul_assoc, mul_div_cancel₀ _ (hv y).ne,
      map_smulₛₗ, hy, map_mul, starRingEnd_self_apply]
  have hm (w) (hw : w ∈ D.A.latticeQ cmPt) : g w ∈ B.latticeQ cmPt := by
    obtain ⟨r, rfl⟩ := he.le hw
    rw [hπ r]
    exact hl _ (he.ge ⟨_, rfl⟩)
  have hx := ray_zero_iff.mpr (hb x)
  have hr := hx.map_latticeQ D.av hB g hm
  rw [hg] at hr
  have ne := (hv x).ne
  have ne' := (map_ne_zero (starRingEnd ℂ)).mpr ne
  rw [← (hv x).mclass, ← mclass_conj, ← sub_eq_zero, ← mclass_div ne' ne]
  rw [← add_zero (mclass _)]
  exact ((ha _ hx).scale (MClass.Has.self (t x))).unique hr
    (smul_ne_zero (div_ne_zero ne' ne) ((map_ne_zero_iff _ hi).mpr (b.ne_zero _)))

variable [PairTheory]

omit [ExpTheory] [HomTheory] [UVETheory] [PairTheory] in
lemma conj_tate : MClass.conj (mclass tatePeriod) = mclass tatePeriod := by
  rw [← mclass_conj, conj_tatePeriod, mclass_neg]

lemma conj_value (D : CMData E) (x : E →+* ℂ) :
    MClass.conj (D.value x) = D.value x := by
  obtain ⟨p, hp⟩ := D.exists_hasType
  have h := hp.conj_value_hol (D.A.cart _) (D.av.baseChange _)
  by_cases hx : x ∈ p
  · exact h ⟨x, hx⟩
  · have hs : MClass.conj (D.value (star x)) = D.value (star x) :=
      h ⟨star x, by simp [hx]⟩
    rw [eq_sub_iff_add_eq.mpr (D.value_polarization x), map_sub, hs, conj_tate]

end CMData

theorem CMConjugation.assemblyStep [UVETheory] [PairTheory] : CMConjugation := by
  change cmSpace ≤ LinearMap.eqLocus (MClass.conj : MClass →ₗ[ℚ] MClass) LinearMap.id
  refine cmSpace_le CMData.conj_tate ?_
  rintro _ ⟨_, _, _, _, D, x, h⟩
  rw [h.mclass]
  exact D.conj_value x

end OAI.NumberTheory.Transcendence.Exponential
