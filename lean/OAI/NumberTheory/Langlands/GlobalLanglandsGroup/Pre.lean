module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LLCAPI
public import OAI.NumberTheory.Langlands.FiniteRS.PairAPI
public import OAI.NumberTheory.Langlands.BZ.Classification
public import OAI.NumberTheory.Langlands.LocalReciprocity.Reciprocity
import OAI.NumberTheory.Langlands.BZ.RankOne
import OAI.NumberTheory.Langlands.LocalChar.LocalCharFinite

/-!
# Pre-epsilon

On the parameter side using a (not yet canonical) correspondence.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

open BZ FiniteRS

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {ψ : AddCharacter K}

abbrev WDParam (K : Type) [NontriviallyNormedField K] [LocalFld K]
    [IsUltrametricDist K] := Param (LocalWeil K × SU2)

lemma IsRec.nu [LocalReciprocity] {f : Irr K → WDParam K}
    (h : IsRec f) (π : Irr K) (s : ℂ) :
    f (π.nu s) = (f π).twist s := by
  rw [Irr.nu,h.twist,LocalChar.toParam_normPow,← Param.twist_sp,Param.one_sp_zero,
    Param.mul_twist,mul_one]

namespace ScRec

abbrev AllFormal := ∀ (K : Type) [NontriviallyNormedField K] [LocalFld K]
  [IsUltrametricDist K], Formal K

variable (r : ScRec K)

def pre (ψ : AddCharacter K) (P : WDParam K) : MerUnits :=
  pairEpsilon ψ (Function.invFun r.extend P) (.ofChar 1)

variable [Formal K]

lemma pre_extend (π : Irr K) :
    r.pre ψ (r.extend π) = pairEpsilon ψ π (.ofChar 1) := by
  rw [pre,Function.leftInverse_invFun (Formal.isRec r).bijective.injective π]

variable [PairFactors K] (hψ : ψ ≠ 1)
include hψ

lemma pre_add [Classification K] (P Q : WDParam K) :
    r.pre ψ (P+Q) = r.pre ψ P * r.pre ψ Q := by
  have R := Formal.isRec r
  obtain ⟨π,rfl⟩ := R.bijective.surjective P
  obtain ⟨τ,rfl⟩ := R.bijective.surjective Q
  let b := π ::ₘ ({τ} : Multiset (Irr K))
  have e := Irr.blocks_ofBlocks (b.bind Irr.blocks)
  have g := R.blocks e
  simp only [b, Multiset.map_cons,Multiset.map_singleton,Multiset.sum_cons,Multiset.sum_singleton]
    at g
  rw [← g,r.pre_extend,r.pre_extend,r.pre_extend,PairFactors.blocks hψ e]
  simp [b]

lemma pre_line (χ : LocalChar K) :
    r.pre ψ (χ.toParam.sp 0) = χ.epsilon ψ := by
  rw [← (Formal.isRec r).ofChar,r.pre_extend,PairFactors.ofChar hψ,mul_one]

lemma pre_twist [LocalReciprocity] (P : WDParam K) (s : ℂ) :
    r.pre ψ (P.twist s) = (r.pre ψ P).translate s := by
  obtain ⟨π,rfl⟩ := (Formal.isRec r).bijective.surjective P
  rw [← (Formal.isRec r).nu,r.pre_extend,r.pre_extend,PairFactors.nu hψ]

lemma pre_scale (P : WDParam K) (a : Kˣ) {g : LocalWeil K × SU2}
    (e : LocalWeil.classGeom K g.1 = a) :
    r.pre (ψ.scale a) P =
      MerUnits.const (P.detUnit g) *
        ((MerUnits.expLinear (Real.log (modulus K a))).translate (-(1/2))) ^ P.dim *
      r.pre ψ P := by
  have R := Formal.isRec r
  obtain ⟨π,rfl⟩ := R.bijective.surjective P
  have d : (r.extend π).detUnit g = π.central a := Units.ext ((R.det π g).trans (by rw [e]))
  rw [pre_extend,pre_extend,PairFactors.scale hψ,d,R.dim]
  simp

lemma pre_pair_scale [LocalReciprocity] (π τ : Irr K)
    (h : r.pre ψ (r.extend π * r.extend τ) = pairEpsilon ψ π τ) (a : Kˣ) :
    r.pre (ψ.scale a) (r.extend π * r.extend τ) = pairEpsilon (ψ.scale a) π τ := by
  obtain ⟨w,e⟩ := (LocalReciprocity.isTopAb_classGeom K).surjective a
  have R := Formal.isRec r
  have d : (r.extend π * r.extend τ).detUnit (w,1) =
      π.central a ^ τ.rank * τ.central a ^ π.rank := by
    apply Units.ext
    change (_ * _ : WDParam K).det (w,1) = _
    rw [Param.det_mul]
    simp [R.det,R.dim,e]
  rw [r.pre_scale hψ _ a (g := (w,1)) e, d,h,Param.dim_mul,R.dim,R.dim,
    PairFactors.scale hψ]

end ScRec
end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
