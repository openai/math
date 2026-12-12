module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.EffSpace
public import OAI.NumberTheory.Transcendence.MumfordTate.A.KZScope
public import OAI.NumberTheory.Transcendence.Eff.MatrixRank
public import OAI.NumberTheory.Transcendence.Groups.RSys.GenericFull
public import OAI.NumberTheory.Transcendence.Groups.RSys.Tate
public import OAI.NumberTheory.Transcendence.Groups.RSys.ISum

/-!
# Geometric system operations for search
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

open Deep MumfordTate Groups Matrix
open scoped KZScope

class SysKit (pp : PP) : Prop where
  alg : GeometricAlgorithm pp
  generic {K : IntermediateField ℚ ℂ} [NumberField K]
    {n : Type} [DecidableEq n] [Fintype n] {X : Sys K n} :
    GeometricAt pp K X → X.Generic
  tate : GeometricAt pp ⊥ tateSys

class GeoSpaceTools : Prop where
  [kz : KZAPI]
  [pi : KZPI]
  [betti : BettiBasisAPI]
  [gen : GeneratorInput]
  [cell : CellEnum]
  [frame : FrameEnum]

attribute [instance 100] GeoSpaceTools.kz GeoSpaceTools.pi GeoSpaceTools.betti
  GeoSpaceTools.gen GeoSpaceTools.cell GeoSpaceTools.frame

theorem GeoSpaceTools.assemblyStep [KZAPI] [KZPI] [BettiBasisAPI]
    [GeneratorInput] [CellEnum] [FrameEnum] : GeoSpaceTools where

namespace GeoSpace

scoped macro "SFIELD " K:ident ", " t:term : term =>
  `(ALL ($K:ident : IntermediateField ℚ ℂ) [NumberField $K], nfData $K ⟶ₑ $t)

scoped macro "SINDEX " ns:ident+ ", " t:term : term =>
  ns.foldrM (init := t) fun n t =>
    `(ALL ($n:ident : Type) [DecidableEq $n] [Fintype $n] [ERep $n],
      finData $n ⟶ₑ $t)

variable {pp : PP} {K : IntermediateField ℚ ℂ}
  {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

lemma closed : (GeometricAt pp K).TensorClosed :=
  RSys.Pred.tensorClosed_generate _

/-- Tate over ℚ. -/
def tate (pp : PP) [SysKit pp] : GeoSpace pp ⊥ Unit :=
  ⟨tateSys, SysKit.tate⟩

def twisting (x : GeoSpace pp K n) (t : GeoSpace pp K Unit) (a : ℤ) :
    GeoSpace pp K n :=
  ⟨_, closed.tateTwist x.geo t.geo a⟩

abbrev twist [SysKit pp] (x : GeoSpace pp ⊥ n) (a : ℤ) :=
  x.twisting (tate pp) a

def dual (x : GeoSpace pp K n) : GeoSpace pp K n :=
  ⟨_, closed.dual x.geo⟩

def sum {ι : Type} [DecidableEq ι] [Fintype ι] {i : ι → Type}
    [∀ j, DecidableEq (i j)] [∀ j, Fintype (i j)]
    (x : ∀ j, GeoSpace pp K (i j)) : GeoSpace pp K (Σ j, i j) :=
  ⟨RSys.iSum (fun j => (x j).val), closed.iSum (fun j => (x j).geo)⟩

def cell (pp : PP) (K : IntermediateField ℚ ℂ)
    {A : Cell (AlgebraicGeometry.SchFT ℚ)} {d : ℤ}
    (r : A.Frames (algebraMap ℚ ℂ) d n) : GeoSpace pp K n :=
  ⟨r.sys pp K, .of ⟨_,_,r,rfl⟩⟩

section
variable [NumberField K] [SysKit pp]

lemma generic (x : GeoSpace pp K n) (y : GeoSpace pp K m) :
    (x.val.sum y.val).Generic :=
  SysKit.generic (closed.sum x.geo y.geo)

lemma ext_P {x y : GeoSpace pp K n} (h : x.val.P = y.val.P) : x = y := by
  have m : x.val.IsHom y.val 1 := by
    rw [(generic x y).isHom_iff, RSys.dR, h]
    simp
  refine GeoSpace.ext (RSys.ext h (funext fun i => ?_))
  exact Units.ext (by simpa using m.comm i)

end

variable (pp) [SysKit pp] [GeoSpaceTools]

@[effect] lemma enum : Can (SFIELD K, SINDEX n, enumerate (GeoSpace pp K n)) := by
  eff_intro' K n
  eff_apply (SysSearch.enumerate_geoSpace pp SysKit.alg) K (.of n) <;> eff

@[effect] lemma period : Can (SFIELD K, SINDEX n,
    INPUT x : GeoSpace pp K n, getE x.val.P) := by
  eff_intro' K n (x,h)
  eff_apply can_GL_of_val
  · eff
  eff_apply (SysKit.alg (pp := pp)).byPeriod.of_made.can K n x.val eff_body eff_stop
  · eff
  · eff
  eff_apply h

lemma of_period : Can (SFIELD K, SINDEX n,
    ALL x : GeoSpace pp K n, getE x.val.P ⟶ₑ getE x) := by
  eff_intro' K n x +_
  eff_search_eq fun y => y.val.P = x.val.P
  · exact fun y => ⟨ext_P, fun h => h ▸ rfl⟩
  · eff
  · eff

lemma of_period_data : Can (SFIELD K, SINDEX n,
    ALL x : GeoSpace pp K n, sysPeriodData (Geometric pp) K x.val ⟶ₑ getE x) := by
  eff_intro' K n x +h
  eff_apply (of_period pp)
  · eff
  · eff
  eff_apply can_GL_of_val
  · eff
  eff_apply h eff_body eff_stop

@[effect] lemma decEq : Can (SFIELD K, SINDEX n, decEqE (GeoSpace pp K n)) := by
  eff_intro' K n x y
  eff_via x.val.P = y.val.P
  · eff
  · exact propext ⟨ext_P,fun h => h ▸ rfl⟩

omit [SysKit pp] in
@[effect] lemma can_cell : Can (SFIELD K, ECELL ℚ A, INPUT d, SINDEX n,
    INPUT r : A.Frames (algebraMap ℚ ℂ) d n, getE (cell pp K r)) := by
  eff_intro' K A d n r
  eff_use GeoExpr.leaf (r.sys pp K)
  eff_split
  · rw [GeoExpr.input, GeoExpr.tag]
    eff_split
    · eff
    eff_split
    · eff
    eff_apply SysSearch.seed_rat pp K A d (.of n) r <;> eff
  eff_split
  · rw [GeoExpr.frames]
    eff_split
    · eff
    · rfl
  · rw [GeoExpr.Fits]; rfl

omit [GeoSpaceTools] in
@[effect] lemma can_tate : Eff (tate pp) := by
  exact ((SysKit.alg (pp := pp)).algorithm.coverage ⊥ Unit tateSys (by eff)).mpr SysKit.tate

@[effect] lemma can_twisting : Can (SFIELD K, SINDEX n,
    INPUT (x : GeoSpace pp K n) (t : GeoSpace pp K Unit) (a : ℤ),
      getE (x.twisting t a)) := by
  eff_intro' K n x t a
  eff_apply (of_period pp)
  · eff
  · eff
  dsimp only [twisting]
  eff_apply can_GL_of_val
  · eff
  rw [RSys.tateTwist_P, gl_smul_val, Units.val_zpow_eq_zpow_val, gl1_val]
  eff

@[effect] lemma can_dual : Can (SFIELD K, SINDEX n,
    INPUT x : GeoSpace pp K n, getE x.dual) := by
  eff_intro' K n x
  eff_apply (of_period pp)
  · eff
  · eff
  dsimp only [dual]
  eff_apply can_GL_of_val
  · eff
  rw [RSys.dual_P, glDual_val]
  eff

@[effect] lemma can_sum : Can (SFIELD K, SINDEX ι,
    ALL (i : ι → Type) [∀ j, DecidableEq (i j)] [∀ j, Fintype (i j)] [∀ j, ERep (i j)],
      (INPUT j, finData (i j)) ⟶ₑ
      INPUT x : (∀ j, GeoSpace pp K (i j)), getE (sum x)) := by
  eff_intro' K ι i x
  eff_apply (of_period pp)
  · eff
  · eff
  dsimp only [sum]
  eff_apply can_GL_of_val
  · eff
  rw [RSys.iSum_P, glBlock_val]
  eff_intro (a,ha) (b,hb)
  rcases a with ⟨j,a⟩
  rcases b with ⟨k,b⟩
  eff_have : getE j ∧ₑ getE a
  · eff_apply ha
  eff_have : getE k ∧ₑ getE b
  · eff_apply hb
  eff_cases e : j = k
  · eff
  · subst k
    rw [blockDiagonal'_apply_eq]
    eff
  · rw [blockDiagonal'_apply_ne _ _ _ e]
    eff

local notation "cc" => algebraMap ℚ ℂ
attribute [local effect] GeneratorInput.base

@[effect] lemma semi_hom : Can (SFIELD K, SINDEX n m,
    INPUT (x : GeoSpace pp K n) (y : GeoSpace pp K m) (b : Matrix m n ℚ),
      semi (x.val.IsHom y.val (b.map cc))) := by
  eff_intro' K n m x y b
  rw [(generic x y).isHom_iff,
    and_iff_right (isRationalPoint_matrix_iff_range.mpr ⟨b,rfl⟩),
    isRationalPoint_matrix_iff_range]
  unfold RSys.dR
  eff

@[effect] lemma semi_subquotient : Can (SFIELD K, SINDEX n m,
    INPUT (x : GeoSpace pp K n) (y : GeoSpace pp K m),
      semi (x.val.Subquotient y.val)) := by
  eff_intro' K n m x y
  eff_semi_via ∃ (u : SEFI) (z : GeoSpace pp K u)
    (b : Matrix m u ℚ) (q : Matrix n u ℚ),
    z.val.IsHom y.val (b.map cc) ∧ Function.Injective (b.map cc).mulVec ∧
    z.val.IsHom x.val (q.map cc) ∧ Function.Surjective (q.map cc).mulVec
  · eff
  · constructor
    · rintro ⟨u,z,b,q,h⟩
      exact ⟨u.toFI,z.val,_,_,h⟩
    · rintro ⟨u,Z,i,p,hi,ii,hp,sp⟩
      obtain ⟨b,rfl⟩ := isRationalPoint_matrix_iff_range.mp hi.rat
      obtain ⟨q,rfl⟩ := isRationalPoint_matrix_iff_range.mp hp.rat
      exact ⟨.on u,⟨Z,closed.mono y.geo hi ii⟩,b,q,hi,ii,hp,sp⟩

@[effect] lemma eq_val : Can (SFIELD K, SINDEX n,
    INPUT x y : GeoSpace pp K n, getE (x.val = y.val)) := by
  eff_intro' K n x y
  eff_via x = y
  · eff
  · exact propext ⟨fun h => h ▸ rfl, GeoSpace.ext⟩

@[effect] lemma can_twist : Can (SINDEX n,
    INPUT (x : GeoSpace pp ⊥ n) (a : ℤ), getE (x.twist a)) := by
  unfold twist
  eff

end GeoSpace
end OAI.NumberTheory.Transcendence.Effective
