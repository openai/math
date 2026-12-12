module

public import OAI.NumberTheory.Transcendence.Geo.Topos.GIter
public import OAI.NumberTheory.Transcendence.Geo.Topos.PushCx
public import OAI.NumberTheory.Transcendence.Geo.Cx.Ops

/-!
# Iterated skies

For `A : CxSh S`, write `A.step n` for the (n+1)-fold iterate of the
skyscraper monad (`A.sky` at n=0).

More generally applied to a family `X` of stalk complexes it's called
`CxSh.stage X n`. The first one is `coind X` (coinduction). This file
also gives cofaces.

Note: as elsewhere constant-ring scalar instances (`Scalar`) are
intended for ordinary rings like the base field. If using types of germs,
sections etc. as scalars, be careful not to confuse with the pointwise
action.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open CategoryTheory Opposite

open Site (G GIter)

variable {S : Site} {T : Site} {R : Site}
variable {K : Type*} {L : Type*} [Ring K] [Ring L]

namespace CxSh

variable {A : CxSh S}
variable {X : S.pt → Cx} {Y : S.pt → Cx} {Z : S.pt → Cx}

@[implicit_reducible]
def stage (X : S.pt → Cx) (n : ℕ) : CxSh S where
  stalk p := {
    E i := AddCommGrpCat.of (GIter (fun q => (X q).E i) n p)
    d h := GIter.mapAddHom n (fun q => (X q).d h)
    d_d h h' z := by
      change GIter.map n _ (GIter.map n _ z) = _
      rw [GIter.map_map]
      simp only [Cx.d_d]
      exact GIter.zero_map _ }
  sheets i := GIter.sheets _ n
  additive _ := by change (GIter.sheets _ n).Additive; infer_instance
  d_map h := GIter.sheets_map n (fun q => (X q).d h)

instance (n : ℕ) [∀ p, (X p).Scalar K] : (stage X n).Scalar K where
  scalar p := {
    inst i := GIter.constModule (A := fun q => (X q).E i) K
    d_smul h r z := by
      change GIter.map n _ (GIter.map n (fun _ => (r • ·)) z) =
        GIter.map n (fun _ => (r • ·)) (GIter.map n (fun q => (X q).d h) z)
      rw [GIter.map_map, GIter.map_map]
      simp }
  map i r := GIter.sheets_map n (fun _ x => r • x)

/-- Coinduction (product of skyscrapers). -/
abbrev coind (X : S.pt → Cx) := stage X 0

/-- Iterating the stalk-skyscraper monad n+1 times. -/
abbrev step (A : CxSh S) := stage A.stalk

/-- Once. -/
abbrev sky (A : CxSh S) := step A 0

lemma stage_succ (X : S.pt → Cx) (n : ℕ) :
    stage X (n+1) = (stage X n).sky := rfl

lemma step_succ (A : CxSh S) (n : ℕ) : A.step (n+1) = (A.step n).sky := rfl

example [A.Scalar K] (n : ℕ) : (A.step n).Scalar K := inferInstance

@[implicit_reducible]
def stageMap (n : ℕ) (m : ∀ p, X p ⟶ₖ Y p) : (stage X n).Hom (stage Y n) where
  app _ := {
    f i := GIter.mapAddHom n (fun p => (m p).f i)
    comm {i j} h x := by
      change GIter.map n (fun p => (Y p).d h) (GIter.map n (fun p => (m p).f i) x) =
        GIter.map n (fun p => (m p).f j) (GIter.map n (fun p => (X p).d h) x)
      rw [GIter.map_map, GIter.map_map]
      simp only [Cx.Hom.comm] }
  map i := GIter.sheets_map n (fun p => (m p).f i)

lemma stageMap_id (X : S.pt → Cx) (n : ℕ) :
    stageMap n (fun p => .id (X p)) = .id _ :=
  Hom.ext fun _ => Cx.Hom.ext fun _ x => GIter.map_id x

lemma stageMap_comp (n : ℕ) (k : ∀ p, Y p ⟶ₖ Z p) (m : ∀ p, X p ⟶ₖ Y p) :
    stageMap n (fun p => (k p).comp (m p)) = (stageMap n k).comp (stageMap n m) :=
  Hom.ext fun _ => Cx.Hom.ext fun i x =>
    (GIter.map_map (fun p => (k p).f i) (fun p => (m p).f i) x).symm

namespace Hom

variable {B : CxSh S} {C : CxSh S}

@[implicit_reducible]
def step (u : A.Hom B) (n : ℕ) : (A.step n).Hom (B.step n) := stageMap n u.app

@[simp] lemma step_id (n : ℕ) : (id A).step n = id _ := stageMap_id ..

lemma step_comp (v : B.Hom C) (u : A.Hom B) (n : ℕ) :
    (v.comp u).step n = (v.step n).comp (u.step n) :=
  stageMap_comp n v.app u.app

@[simp] lemma step_zero (n : ℕ) : (0 : A.Hom B).step n = 0 :=
  ext fun _ => Cx.Hom.ext fun _ x => GIter.zero_map x

@[simp] lemma step_add (u v : A.Hom B) (n : ℕ) :
    (u+v).step n = u.step n + v.step n :=
  ext fun _ => Cx.Hom.ext fun i x =>
    (GIter.add_map (fun p => (u.app p).f i) (fun p => (v.app p).f i) x).symm

abbrev sky (u : A.Hom B) : A.sky.Hom B.sky := u.step 0

lemma step_succ (u : A.Hom B) (n : ℕ) : u.step (n+1) = (u.step n).sky := rfl

end Hom

@[implicit_reducible]
def stageArrow {Y : T.pt → Cx} (n : ℕ) (f : Geom T S)
    (m : ∀ p, X (f p) ⟶ₖ Y p) : (stage X n).Arrow (stage Y n) where
  base := f
  app _ := {
    f i := f.itAddHom n (fun p => (m p).f i)
    comm {i j} h x := by
      change GIter.map n (fun p => (Y p).d h) (f.it n (fun p => (m p).f i) x) =
        f.it n (fun p => (m p).f j) (GIter.map n (fun p => (X p).d h) x)
      rw [f.map_it, f.it_map]
      simp only [Cx.Hom.comm] }
  map i := f.sheets_it (A := fun q => (X q).E i) n (fun p => (m p).f i)

@[implicit_reducible]
def Arrow.step {B : CxSh T} (u : A.Arrow B) (n : ℕ) : (A.step n).Arrow (B.step n) :=
  stageArrow n u.base u.app

lemma Hom.arrow_step {B : CxSh S} (u : A.Hom B) (n : ℕ) :
    (u.step n).arrow = u.arrow.step n :=
  Arrow.ext rfl fun p => heq_of_eq (Cx.Hom.ext fun i x =>
    (congrFun (Geom.id_it (fun p => (u.app p).f i) p) x).symm)

namespace Arrow
variable {B : CxSh T} {C : CxSh R}

lemma step_base (u : A.Arrow B) (n : ℕ) : (u.step n).base = u.base := rfl

@[simp] lemma step_id (n : ℕ) : (id A).step n = id _ := by
  rw [id, ← Hom.arrow_step, Hom.step_id]
  rfl

lemma step_comp (v : B.Arrow C) (u : A.Arrow B) (n : ℕ) :
    (v.comp u).step n = (v.step n).comp (u.step n) := by
  refine ext_apply rfl (fun p _ i x => ?_)
  exact (u.base.it_it (A := fun q => (A.stalk q).E i)
    (X := fun q => (B.stalk q).E i) (Z := fun q => (C.stalk q).E i)
    v.base (fun q => (u.app q).f i) (fun q => (v.app q).f i) p x).symm

abbrev sky (u : A.Arrow B) : A.sky.Arrow B.sky := u.step 0

lemma step_succ (u : A.Arrow B) (n : ℕ) : u.step (n+1) = (u.step n).sky := rfl

lemma Semilinear.step [A.Scalar K] [B.Scalar L] {σ : K →+* L}
    {u : A.Arrow B} (h : u.Semilinear σ) (n : ℕ) :
    (u.step n).Semilinear σ := by
  intro p i r x
  change u.base.it n (fun p => (u.app p).f i) (GIter.map n (fun _ => (r • ·)) x) =
    GIter.map n (fun _ => (σ r • ·)) (u.base.it n (fun p => (u.app p).f i) x)
  rw [u.base.it_map, u.base.map_it]
  simp only [fun p => h p i r]

lemma Linear.step [A.Scalar K] [B.Scalar K] {u : A.Arrow B}
    (h : u.Linear K) (n : ℕ) : (u.step n).Linear K :=
  h.semi.step n

end Arrow

lemma Hom.Semilinear.step {B : CxSh S} [A.Scalar K] [B.Scalar L] {σ : K →+* L}
    {u : A.Hom B} (h : u.Semilinear σ) (n : ℕ) :
    (u.step n).Semilinear σ := by
  change (u.step n).arrow.Semilinear σ
  rw [Hom.arrow_step]; exact h.arrow.step n

lemma Hom.Linear.step {B : CxSh S} [A.Scalar K] [B.Scalar K]
    {u : A.Hom B} (h : u.Linear K) (n : ℕ) : (u.step n).Linear K :=
  h.semi.step n

def coact (A : CxSh S) : A.Hom A.sky where
  app p := {
    f i := (A.sheets i).coactAddHom p
    comm h x := ((A.d_map h).coact p x).symm }
  map i := G.sheets_coact (A.sheets i)

lemma coact_linear [A.Scalar K] : A.coact.Linear K :=
  fun p i r => ((A.sheets i).map_scalar r).coact p

lemma coact_naturality {B : CxSh S} (u : A.Hom B) :
    B.coact.comp u = u.sky.comp A.coact :=
  Hom.ext fun p => Cx.Hom.ext fun i x => (u.map i).coact p x

lemma coact_naturalityArrow {B : CxSh T} (u : A.Arrow B) :
    B.coact.arrow.comp u = u.sky.comp A.coact.arrow :=
  Arrow.ext ((Geom.comp_id u.base).trans (Geom.id_comp u.base).symm)
    fun p => heq_of_eq <| Cx.Hom.ext fun i x =>
      (u.base.map_pull_iff_coact _ _ _).mp (u.map i) p x

section
variable (X)

/-- Counit at individual points. -/
def extract (p : S.pt) : (coind X).stalk p ⟶ₖ X p where
  f i := G.extractAddHom (A := fun q => (X q).E i)
  comm h x := (G.extract_map (fun q => (X q).d h) x).symm

lemma extract_linear [∀ p, (X p).Scalar K] (p : S.pt) :
    (extract X p).Linear K :=
  fun _ _ x => G.extract_map _ x

/-- Evaluation of a coinduced section. -/
def extractEval (U : Sh S) (p : S.pt) (x : U p) :
    (coind X).sectionCx U ⟶ₖ X p :=
  (extract X p).comp ((coind X).sectionEval U p x)

lemma extractEval_linear [∀ p, (X p).Scalar K] (U : Sh S) (p x) :
    (extractEval X U p x).Linear K :=
  (extract_linear X p).comp (sectionEval_linear (coind X) U p x)

lemma extractEval_bijective (U : Sh S) (i) :
    Function.Bijective (fun s p x => (extractEval X U p x).f i s) :=
  (G.skyEquiv U.sheets (fun p => (X p).E i)).bijective

lemma extractEval_ext {U : Sh S} {i} {s t : ((coind X).sectionCx U).E i}
    (h : ∀ p x, (extractEval X U p x).f i s = (extractEval X U p x).f i t) : s = t :=
  (extractEval_bijective X U i).1 (funext fun p => funext (h p))

end

@[simp] lemma extract_coact (p : S.pt) :
    (extract _ p).comp (A.coact.app p) = .id _ :=
  Cx.Hom.ext fun i x => (A.sheets i).extract_coact p x

lemma extract_stageMap (m : ∀ p, X p ⟶ₖ Y p) (p : S.pt) :
    (extract Y p).comp ((stageMap 0 m).app p) = (m p).comp (extract X p) :=
  Cx.Hom.ext fun i x => G.extract_map (fun q => (m q).f i) x

lemma extract_stageArrow {Y : T.pt → Cx} (f : Geom T S)
    (m : ∀ p, X (f p) ⟶ₖ Y p) (p : T.pt) :
    (extract Y p).comp ((stageArrow 0 f m).app p) = (m p).comp (extract X (f p)) :=
  Cx.Hom.ext fun i x => f.extract_gOver (A := fun q => (X q).E i) (fun q => (m q).f i) x

lemma Hom.extract_sky {B : CxSh S} (u : A.Hom B) (p : S.pt) :
    (extract B.stalk p).comp (u.sky.app p) = (u.app p).comp (extract A.stalk p) :=
  extract_stageMap u.app p

lemma Arrow.extract_sky {B : CxSh T} (u : A.Arrow B) (p : T.pt) :
    (extract B.stalk p).comp (u.sky.app p) = (u.app p).comp (extract A.stalk (u.base p)) :=
  extract_stageArrow u.base u.app p

lemma Hom.sky_square {B : CxSh S} {C : CxSh S} {D : CxSh S}
    {u : A.Hom B} {v : C.Hom D} {i : A.Hom C} {j : B.Hom D}
    (h : j.comp u = v.comp i) : j.sky.comp u.sky = v.sky.comp i.sky :=
  (step_comp j u 0).symm.trans ((congrArg sky h).trans (step_comp v i 0))

lemma Arrow.sky_naturality {B : CxSh T} {C : CxSh S} {D : CxSh T}
    {u : A.Arrow B} {v : C.Arrow D} {i : A.Hom C} {j : B.Hom D}
    (h : j.arrow.comp u = v.comp i.arrow) :
    j.sky.arrow.comp u.sky = v.sky.comp i.sky.arrow := by
  rw [Hom.arrow_step, Hom.arrow_step, ← step_comp, ← step_comp, h]

variable (A)

/-- Coface. -/
def coface {n : ℕ} : Fin (n+2) → (A.step n).Hom (A.step (n+1)) :=
  Nat.rec (motive := fun n => Fin (n+2) → (A.step n).Hom (A.step (n+1)))
    (Fin.cases (A.step 0).coact (fun _ => A.coact.sky))
    (fun n m => Fin.cases (A.step (n+1)).coact (fun i => (m i).sky)) n

lemma coface_zero {n : ℕ} : A.coface (0 : Fin (n+2)) = (A.step n).coact := by
  cases n <;> rfl

lemma coface_one : A.coface (1 : Fin 2) = A.coact.sky := rfl

lemma coface_succ {n : ℕ} (i : Fin (n+2)) :
    A.coface i.succ = (A.coface i).sky := rfl

lemma coface_coact :
    (A.coface 0).comp A.coact = (A.coface 1).comp A.coact :=
  coact_naturality A.coact

lemma coface_coface {n : ℕ} {i j : Fin (n+2)} (h : i ≤ j) :
    (A.coface j.succ).comp (A.coface i) = (A.coface i.castSucc).comp (A.coface j) := by
  have h0 (n : ℕ) (j : Fin (n+2)) :
      (A.coface j.succ).comp (A.coface 0) = (A.coface 0).comp (A.coface j) := by
    rw [coface_zero, coface_zero, coface_succ]
    exact (coact_naturality (A.coface j)).symm
  induction n with
  | zero =>
    cases i using Fin.cases
    · exact h0 0 j
    rename_i i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 1 := le_antisymm (Fin.le_last _) h
    exact Hom.sky_square A.coface_coact.symm
  | succ n ih =>
    cases i using Fin.cases
    · exact h0 _ j
    cases j using Fin.cases
    · simp at h
    rename_i i j
    exact Hom.sky_square (ih (Fin.succ_le_succ_iff.mp h))

lemma coface_linear [A.Scalar K] {n : ℕ} (i : Fin (n+2)) :
    (A.coface i).Linear K := by
  induction n with
  | zero =>
    cases i using Fin.cases
    · exact (A.step 0).coact_linear
    rename_i i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact (A.coact_linear (K := K)).step 0
  | succ n ih =>
    cases i using Fin.cases
    · exact (A.step _).coact_linear
    rename_i i
    exact (ih i).step 0

variable {A}

lemma Arrow.coface {B : CxSh T} (u : A.Arrow B) {n : ℕ} (i : Fin (n+2)) :
    (B.coface i).arrow.comp (u.step n) =
      (u.step (n+1)).comp (A.coface i).arrow := by
  induction n with
  | zero =>
    cases i using Fin.cases
    · exact coact_naturalityArrow (u.step 0)
    rename_i i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact sky_naturality (coact_naturalityArrow u)
  | succ n ih =>
    cases i using Fin.cases
    · exact coact_naturalityArrow (u.step (n+1))
    rename_i i
    exact sky_naturality (ih i)

lemma Hom.coface {B : CxSh S} (u : A.Hom B) {n : ℕ} (i : Fin (n+2)) :
    (B.coface i).comp (u.step n) = (u.step (n+1)).comp (A.coface i) := by
  apply arrow_injective
  rw [comp_arrow, comp_arrow, arrow_step, arrow_step]
  exact u.arrow.coface i

end CxSh
end OAI.NumberTheory.Transcendence
