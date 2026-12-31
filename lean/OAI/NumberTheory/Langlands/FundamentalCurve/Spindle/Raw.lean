module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCat
public import OAI.NumberTheory.Langlands.RankedUltralimitTensor
public import OAI.NumberTheory.Langlands.ULPlan.Family
public import OAI.NumberTheory.Langlands.ULPlan.TensorFun
public import OAI.NumberTheory.Langlands.TensorFunctorComposition

/-!
# Raw and clear objects

For Spindle, work with length-ultralimit generics, before making
any actual arithmetic landing.
* `Raw U R` limit raw generics
* `Clear U R` limit neutrals
* `amber U R` inclusion of Clear in Raw (exact tensor)

-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open scoped Ac
open ArithmeticIntersections Filter

variable {I : Type} (U : UFrame I) (R : Arith)

abbrev rawPlan := U.ranked (fun _ => R.G)
abbrev clearPlan := U.ranked (fun _ => R.N)

theorem amber_pass :
    (clearPlan U R).PassFamily (rawPlan U R) id (fun _ => R.nGen) :=
  (clearPlan U R).pass_family _ _ _ tendsto_id (fun _ h => h)
    (Eventually.of_forall (fun _ => R.exact_nGen)) (Eventually.of_forall (fun _ _ => rfl))

variable [Serre.Available.{0}]

abbrev Raw := (rawPlan U R).cat
abbrev Clear := (clearPlan U R).cat

variable [R.NeutralTensor]

/-- Clear to raw. -/
@[instance_reducible] def amber : TFun (Clear U R) (Raw U R) :=
  (clearPlan U R).sendT (rawPlan U R) (fun i => ((clearPlan U R).evalT i).seq R.nGenT)
    (amber_pass U R)

theorem amber_exact : (amber U R).toAF.Exact :=
  (clearPlan U R).send_exact _ _ (amber_pass U R)

theorem amber_len (X : Clear U R) : len _ (amber U R X) = len _ X := rfl

@[simp] theorem rep_amber (X : Clear U R) (i : I) :
    (amber U R X).rep i = R.nGen (X.rep i) := rfl

theorem amber_map (X Y : Clear U R) (f : ∀ i, Mor (X.rep i) (Y.rep i)) :
    (amber U R).map ((clearPlan U R).map X Y f) =
      (rawPlan U R).map (amber U R X) (amber U R Y) (fun i => R.nGen.map (f i)) :=
  (clearPlan U R).sendFamily_map _ _ _ (amber_pass U R) X Y f

theorem amber_sub (X : Clear U R) (s : ∀ i, Sb (X.rep i)) :
    (amber U R).toAF.sub ((clearPlan U R).sub X s) =
      (rawPlan U R).sub (amber U R X) (fun i => R.nGen.sub (s i)) :=
  (clearPlan U R).sendFamily_sub _ _ _ (amber_pass U R) X s

theorem amber_mul (X Y : Clear U R) : (amber U R).mul X Y = IsoA.refl _ := by
  apply IsoA.ext
  let A := amber U R (X ⊗ₒ Y)
  have (i : I) : ((((clearPlan U R).evalT i).seq R.nGenT).mul
      ((clearPlan U R).repr X) ((clearPlan U R).repr Y)).hom =
      aid (A.rep i) := by
    change aid _ ≫ₐ R.nGen.map (aid (X.rep i ⊗ₒ Y.rep i)) = _
    rw [Mor.aid_seq, AF.map_aid]
    rfl
  exact (rawPlan U R).map_congr A A this

theorem amber_unit : (amber U R).unit = IsoA.refl _ := by
  apply IsoA.ext
  let A := tUnit (Raw U R)
  have (i : I) : ((((clearPlan U R).evalT i).seq R.nGenT).unit).hom = aid (A.rep i) := by
    change aid _ ≫ₐ R.nGen.map (aid (tUnit R.N)) = _
    rw [Mor.aid_seq, AF.map_aid]
    rfl
  exact (rawPlan U R).map_congr A A this

theorem amber_bip (X Y : Clear U R) : (amber U R).bipIso X Y = IsoA.refl _ := by
  apply IsoA.ext
  apply bip.ext_in
  · rw [AF.bipIso_hom_fst, IsoA.refl_hom, Mor.aid_seq]
    refine (amber_map U R (bip X Y) X fun i => bip.fst (Y := Y.rep i)).trans ?_
    exact (rawPlan U R).map_congr _ _ fun i =>
      (R.ofN (X.rep i)).map_fst (R.ofN (Y.rep i))
  · rw [AF.bipIso_hom_snd, IsoA.refl_hom, Mor.aid_seq]
    refine (amber_map U R (bip X Y) Y fun i => bip.snd (X := X.rep i)).trans ?_
    exact (rawPlan U R).map_congr _ _ fun i =>
      (R.ofN (X.rep i)).map_snd (R.ofN (Y.rep i))

variable {U R} {X : Clear U R}

/-- Clear raw cut: represented by actual neutrals. -/
def ClearCut (K : Sb (amber U R X)) : Prop :=
  ∃ k : Sb X, (amber U R).toAF.sub k = K

theorem clearCut_iff (K : Sb (amber U R X)) :
    ClearCut K ↔ ∃ s : ∀ i, Sb (X.rep i),
      (rawPlan U R).sub (amber U R X) (fun i => R.nGen.sub (s i)) = K := by
  simp only [ClearCut, ← amber_sub]
  exact ((clearPlan U R).sub_surjective X).exists

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
