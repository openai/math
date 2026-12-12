module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.Words
public import OAI.NumberTheory.Transcendence.Geo.Log.RingForms

/-! # Words in global forms

Interpretation of the representation of global ordinary differential forms
via sums of words in global sections.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

namespace OAI.NumberTheory.Transcendence.Effective

open Geo

attribute [local irreducible]
  DiffSpace.derived DiffSpace.sections DiffSpace.into
  LogFam.space LogFam.Map.space LogFam.spaceScalar

namespace NForms

variable {R S : Type} [CommRing R] [CommRing S] (X : SchFT R) {i j : ℤ}

/-- Global forms complex. -/
abbrev cx := (NΓ R).obj (op X)

/-- Units log family. -/
abbrev fam := (LogFam.ofSFT _).obj X

/-- Form to its family of stalk values. -/
def raw (i : ℤ) : (cx X).E i →+ (fam X).raw := (fam X).rawVal i

lemma raw_apply (x : (cx X).E i) : raw X i x = value X x := rfl

lemma raw_injective (i) : Function.Injective (raw X i) := (fam X).rawVal_injective i

/-- Ring-forms on Γ(X). -/
abbrev rd := LogFam.rd (Sp.adj X.π)

/-- Evaluate a sum of words algebraically. -/
def algebraic (l : DWords Γ(X.X, ⊤)) : (rd X).Forms :=
  l.eval (rd X).of (rd X).Dx

set_option backward.isDefEq.respectTransparency.types false in
lemma raw_algebraic (l : DWords Γ(X.X, ⊤)) :
    (fam X).globalCoord.toRaw.f (algebraic X l) = eval X l := by
  funext p
  rw [LogFam.RingCoord.toRaw_apply, algebraic]
  refine (DWords.map_eval _ _ _ _).trans ?_
  rw [eval]
  congr 1
  · funext a
    exact (Diff.Allows.map_of _ _).trans <|
      congrArg _ ((fam X).globalCoord_coords a p)
  · funext a
    exact (Diff.Allows.map_Dx _ _).trans <|
      congrArg _ ((fam X).globalCoord_coords a p)

/-- Sum of words to term of the complex. -/
def mk (l : DWords Γ(X.X, ⊤)) (hl : l.Deg i) : (cx X).E i :=
  (fam X).globalCoord.toSec.f i ⟨algebraic X l, hl.forms_mem (rd X)⟩

lemma raw_mk (l : DWords Γ(X.X, ⊤)) (hl : l.Deg i) :
    raw X i (mk X l hl) = eval X l := by
  rw [raw, mk, LogFam.RingCoord.rawVal_toSec]
  exact raw_algebraic X l

lemma mk_eq_iff (l : DWords Γ(X.X, ⊤)) (hl : l.Deg i) (x : (cx X).E i) :
    mk X l hl = x ↔ eval X l = value X x := by
  rw [← raw_apply, ← raw_mk X l hl, (raw_injective X i).eq_iff]

lemma model [IsAffine X.X] : (fam X).globalCoord.AffineModel := by
  let : IsAffine (fam X).X := inferInstanceAs (IsAffine X.X)
  exact (fam X).affineModel_globalCoord (LogSch.unitsMap_strict X.π)

set_option backward.isDefEq.respectTransparency.types false in
lemma mk_eq_zero_iff [IsAffine X.X] (l : DWords Γ(X.X, ⊤)) (hl : l.Deg i) :
    mk X l hl = 0 ↔ algebraic X l = 0 := by
  rw [← (raw_injective X i).eq_iff, raw_mk, map_zero, ← raw_algebraic,
    map_eq_zero_iff _ (model X).toRaw_injective]
  rfl

lemma mk_surj [IsAffine X.X] (x : (cx X).E i) :
    ∃ (l : DWords Γ(X.X, ⊤)) (hl : l.Deg i), mk X l hl = x := by
  obtain ⟨⟨a,ha⟩,rfl⟩ := ((model X).toSec_bij i).surjective x
  obtain ⟨l,hl,e⟩ := DWords.forms_words (rd X) (fun _ ↦ isUnit_one) ha
  subst a
  exact ⟨l,hl,rfl⟩

lemma mk_nil (i : ℤ) : mk X [] (i := i) DWords.deg_nil = 0 := by
  apply raw_injective X
  rw [raw_mk, map_zero]
  rfl

variable (l m : DWords Γ(X.X, ⊤))

lemma mk_append (hl : l.Deg i) (hm : m.Deg i) :
    mk X (l ++ m) (hl.append hm) = mk X l hl + mk X m hm := by
  apply raw_injective X
  rw [raw_mk, map_add, raw_mk, raw_mk]
  exact funext (fun p ↦ DWords.eval_append ..)

set_option backward.isDefEq.respectTransparency.types false in
lemma raw_mk_wedge (hl : l.Deg i) (hm : m.Deg j) :
    raw X (i+j) (mk X (l.wedge m) (hl.wedge hm)) =
      raw X i (mk X l hl) * raw X j (mk X m hm) := by
  rw [raw_mk, raw_mk, raw_mk,
    ← raw_algebraic, ← raw_algebraic, ← raw_algebraic, ← map_mul]
  exact congrArg _ (DWords.eval_forms_wedge ..)

lemma mk_diff (hl : l.Deg i) :
    mk X l.diff hl.diff = (cx X).d rfl (mk X l hl) := by
  rw [mk, mk]
  refine Eq.trans ?_ ((fam X).globalCoord.toSec.comm _ _).symm
  congr 1
  ext
  exact DWords.eval_forms_diff (rd X) l

lemma raw_mk_base (a : Γ(X.X, ⊤)) :
    raw X 0 (mk X (.base a) (DWords.deg_base a)) =
      (fam X).rawOf (X.X.toSpecΓ.spCoord a) := by
  rw [raw_mk, ← raw_algebraic, algebraic, DWords.eval_base]
  exact (fam X).globalCoord.toRaw_of a

lemma raw_mk_const (a : R) :
    raw X 0 (mk X (.base (Sp.adj X.π a)) (DWords.deg_base _)) =
      (fam X).rawOf (X.π.spCoord a) := by
  have e : X.X.toSpecΓ ≫ Sp.map (Sp.adj X.π) = X.π := Sp.adj.left_inv X.π
  rw [raw_mk_base, ← Scheme.Hom.spCoord_comp_map, e]

lemma raw_smul (a : R) (x : (cx X).E i) :
    raw X i (a • x) = (fam X).rawOf (X.π.spCoord a) * raw X i x := by
  have e := X.π.comp_spCoord (𝟙 _) a
  rw [Category.comp_id] at e
  rw [e]
  with_unfolding_all exact (fam X).rawVal_smul (LogSch.spScalars R) a x

lemma raw_mk_congr (hl : l.Deg i) (hl' : l.Deg j) :
    raw X i (mk X l hl) = raw X j (mk X l hl') := by rw [raw_mk, raw_mk]

lemma smul_mk (a : R) (hl : l.Deg i) :
    a • mk X l hl = mk X ((DWords.base (Sp.adj X.π a)).wedge l)
      (zero_add i ▸ (DWords.deg_base _).wedge hl) := by
  apply raw_injective X
  rw [raw_smul, ← raw_mk_const, ← raw_mk_wedge]
  exact raw_mk_congr ..

/-! ## Pullback -/

set_option backward.isDefEq.respectTransparency.types false in
lemma raw_eval_map {Y : SchFT S}
    {u : LogSch.units (Sp S) ⟶ LogSch.units (Sp R)}
    (g : (fam Y).Map (fam X) u) :
    g.raw.f (eval X l) = eval Y (l.subst (g.hom.hom.app ⊤)) := by
  funext p
  rw [LogFam.Map.raw_apply, eval, eval, DWords.eval_subst]
  refine (DWords.map_eval ..).trans ?_
  congr 1
  · funext a
    exact (Diff.Allows.map_of _ _).trans <|
      congrArg _ (g.hom.hom.mapOs_germOs ⊤ p trivial a)
  · funext a
    exact (Diff.Allows.map_Dx _ _).trans <|
      congrArg _ (g.hom.hom.mapOs_germOs ⊤ p trivial a)

lemma map_mk₀ {Y : SchFT S}
    {u : LogSch.units (Sp S) ⟶ LogSch.units (Sp R)}
    (g : (fam Y).Map (fam X) u) (hl : l.Deg i) :
    (DiffSpace.sections.map g.space).f i (mk X l hl) =
      mk Y (l.subst (g.hom.hom.app ⊤)) (hl.subst _) := by
  apply raw_injective Y
  refine (LogFam.rawVal_map ..).trans ?_
  change g.raw.f (raw X i (mk X l hl)) = _
  rw [raw_mk, raw_eval_map, raw_mk]

lemma map_mk {Y : SchFT R} (g : Y ⟶ X) (hl : l.Deg i) :
    ((NΓ R).map g.op).f i (mk X l hl) =
      mk Y (l.subst g.hom.appTop) (hl.subst _) :=
  map_mk₀ X l ((LogFam.ofSFT _).map g) hl

lemma base_mk (σ : R →+* S) (hl : l.Deg i) :
    ((NΓbase σ).app (op X)).f i (mk X l hl) =
      mk (X.baseChange (Sp.map σ)) (l.subst (X.cart _).hom.appTop) (hl.subst _) :=
  map_mk₀ X l ((naiveCart σ).app X) hl

end NForms
end OAI.NumberTheory.Transcendence.Effective
