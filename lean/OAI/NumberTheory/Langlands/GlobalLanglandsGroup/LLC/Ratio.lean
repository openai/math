module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.ScRec.Weight
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.WeakRec.Weak
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LLC.FiniteProduct
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.CoeffCorr
public import OAI.NumberTheory.Langlands.MotionArc.Arc
import OAI.NumberTheory.Langlands.BZ.Char
import OAI.NumberTheory.Langlands.BZ.RankOne
import OAI.NumberTheory.Langlands.Param.Unitary

/-!
# Global comparison in terms of L ratios

Given the basic L ratio identities: extend to all unitary parameters
and isolate pair compatibility on USC.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LLC

open Langlands

open Langlands.BZ Langlands.FiniteRS

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [HasCoeff K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

abbrev C {n : ℕ} (π : UCusp F n) : Param (ZF K ι) :=
  (coeff K ι π).toParam

abbrev here {n : ℕ} (π : UCusp F n) (v : FinPlace F) : Irr v.Comp :=
  (π.loc v).toIrr

structure Ratio where
  val {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
    (P : Param (ZF K ι)) : MerUnits
  add {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
    {P Q : Param (ZF K ι)} (hp : P.Unitary) (hq : Q.Unitary) :
    val (P+Q) = val P * val Q
  pair {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)
    {n m : ℕ} [NeZero n] [NeZero m] (π : UCusp F n) (τ : UCusp F m) :
    FiniteProduct (fun v => pairEpsilon (stdCharacter _) (here π v) (here τ v))
      (val (C K ι π * C K ι τ))
  ind {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    {ι : ClosureHom ℚ F} {ι' : ClosureHom ℚ E} (a : MotionArc K ι ι')
    {P Q : Param (ZF K ι')} (hp : P.Unitary) (hq : Q.Unitary) (hd : P.dim = Q.dim) :
    val (P.ind a.map) / val (Q.ind a.map) = val P / val Q

lemma C_unitary {n : ℕ} (π : UCusp F n) : (C K ι π).Unitary :=
  URep.Class.unitary_toParam _

variable [HasLoc K] [WeakRec K]

@[no_expose] def r (v : FinPlace F) : ScRec v.Comp :=
  (WeakRec.finite (K := K) ι v).choose

lemma loc {n : ℕ} [NeZero n] (π : UCusp F n) (v : FinPlace F) :
    (C K ι π).locFin v = (r K ι v).extend (here π v) :=
  (WeakRec.finite (K := K) ι v).choose_spec.1 π

lemma conducts (v : FinPlace F) : (r K ι v).Conducts :=
  (WeakRec.finite (K := K) ι v).choose_spec.2

variable {K ι} (R : Ratio K) [Corr K]

omit [HasLoc K] [WeakRec K] in
lemma surj (P : Param (ZF K ι)) (hp : P.Unitary) (hs : P.Simple) :
    ∃ (n : ℕ) (_ : NeZero n) (π : UCusp F n), C K ι π = P := by
  obtain ⟨x,rfl⟩ := P.unitary_iff_exists.mp hp
  have : NeZero x.dim := ⟨(x.dim_toParam ▸ hs.dim_pos).ne'⟩
  obtain ⟨π,e⟩ := Corr.surjective K ι x (x.simple_toParam.mp hs) rfl
  exact ⟨_,this,π,congrArg URep.Class.toParam e⟩

variable [ScRec.AllFormal] [PairTheory] [AllClassification]

lemma Ratio.compare (P : Param (ZF K ι)) (hp : P.Unitary) :
    FiniteProduct (fun v => (r K ι v).std (P.locFin v)) (R.val P) := by
  induction P using Param.simple_induction with
  | zero =>
    have e : R.val (0 : Param (ZF K ι)) = 1 := by simpa using R.add hp hp
    rw [e]; simp only [Param.locFin,Param.comp_zero,ScRec.std_zero]
    exact .one
  | add P Q i j =>
    obtain ⟨h,k⟩ := Param.unitary_add.mp hp
    simp only [Param.locFin,Param.comp_add,ScRec.std_add,R.add h k]
    exact (i h).mul (j k)
  | simple P hs =>
    obtain ⟨n,_,π,rfl⟩ := surj P hp hs
    obtain ⟨m,_,τ,e⟩ := surj (1 : Param (ZF K ι)) Param.unitary_one Param.simple_one
    have h := R.pair ι π τ
    rw [e,mul_one] at h
    convert h using 1
    funext v
    have hr := ScRec.Formal.isRec (r K ι v)
    have ht : here τ v = .ofChar 1 := by
      apply hr.bijective.injective
      rw [← loc,e,hr.ofChar,LocalChar.toParam_one,Param.one_sp_zero]
      rfl
    rw [ht,loc,ScRec.std,ScRec.pre_extend]

class Single : Prop where
  usc {F : Type} [Field F] [NumberField F] (v : FinPlace F)
    (σ : UPCusp v.Comp) :
    ∃ π : UCusp F σ.rank, here π v = σ.toIrr ∧ ∀ w ≠ v, (here π w).Spherical

variable [LocalReciprocity] [Single] (ι)

include R in
lemma Ratio.usc (v : FinPlace F) (σ τ : UPCusp v.Comp) :
    (r K ι v).Matches σ.toIrr τ.toIrr := by
  have : NeZero σ.rank := ⟨σ.pos.ne'⟩
  have : NeZero τ.rank := ⟨τ.pos.ne'⟩
  obtain ⟨π,e,h⟩ := Single.usc v σ
  obtain ⟨π',e',h'⟩ := Single.usc v τ
  have h1 := R.pair ι π π'
  have h2 := R.compare _ ((C_unitary K ι π).mul (C_unitary K ι π'))
  have eq := FiniteProduct.single h2 h1 v
  have place (w : FinPlace F) :
      (C K ι π * C K ι π').locFin w =
        (r K ι w).extend (here π w) * (r K ι w).extend (here π' w) := by
    rw [← loc,← loc]; rfl
  simp only [place] at eq
  rw [← e,← e']
  exact eq (fun w hw => (r K ι w).matches_spherical (h w hw) (h' w hw))

omit [PairTheory] [AllClassification] in
lemma one_place (v : FinPlace F) (χ : LocalChar v.Comp) (hχ : χ.IsUnitary) :
    ∃ P : Param (ZF K ι), P.Unitary ∧ P.dim = 1 ∧ P.locFin v = χ.toParam.sp 0 ∧
      ∀ w ≠ v, ∃ η : LocalChar w.Comp, η.Unramified ∧ P.locFin w = η.toParam.sp 0 := by
  obtain ⟨π,e,h⟩ := Single.usc v (.ofChar χ hχ)
  change UCusp F 1 at π
  refine ⟨C K ι π, C_unitary K ι π, ?_, ?_, ?_⟩
  · rw [C,URep.Class.dim_toParam,Corr.dim]
  · rw [loc,e,UPCusp.toIrr_ofChar,(ScRec.Formal.isRec _).ofChar]
  · intro w hw
    have hr := ScRec.Formal.isRec (r K ι w)
    have a := Irr.ofChar_central (x := here π w) rfl
    refine ⟨(here π w).central, ?_, ?_⟩
    · rw [← LocalChar.unramified_sp_zero_toParam,← hr.ofChar,a,hr.unramified]
      exact h _ hw
    · rw [loc,← hr.ofChar,a]

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LLC
