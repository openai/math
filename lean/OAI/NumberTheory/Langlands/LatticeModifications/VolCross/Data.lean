module

public import OAI.NumberTheory.Langlands.AG.Subsp.Subspace
public import OAI.NumberTheory.Langlands.AG.QC.BShort
public import OAI.NumberTheory.Langlands.AG.Grass.Pullback
public import OAI.NumberTheory.Langlands.AG.Grass.Pre
public import OAI.NumberTheory.Langlands.AG.QC.Line.Basic

import OAI.NumberTheory.Langlands.AG.BShortOps

/-!
# Return frame, graph and incidence

Geometric data and constructions of manuscript §15. Quotient convention.
-/

@[expose] public section
noncomputable section

open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.VolCross
open AG Space QC

variable {k : Type} [Field k] {U T : Space k}
variable {A B : CommAlgCat.{0} k} {m : ℕ}

/-- A quotient line, with kernel of rank `m`. -/
structure Axis (m : ℕ) (Q : QC U) where
  X : Line U
  K : QC U
  i : K ⟶ Q
  p : Q ⟶ X.sheaf
  short : BShort i p
  krk : K.HasRank m

def Axis.pull {Q : QC U} (x : Axis m Q) (f : T ⟶ U) :
    Axis m ((QC.pull f).obj Q) where
  X := x.X.pull f
  K := (QC.pull f).obj x.K
  i := (QC.pull f).map x.i
  p := (QC.pull f).map x.p
  short := x.short.pull f
  krk := x.krk.pull f

lemma Axis.surjective {Q : QC U} (x : Axis m Q) : Surjective x.p :=
  fun _ => x.short.appSEPair.surjective

/-- Starting bundle (P dual) with its two lines. -/
structure Frame (m : ℕ) (U : Space k) where
  Q : QC U
  rk : Q.HasRank (m + 1)
  x : Axis m Q
  y : Axis m Q

def Frame.pull (F : Frame m U) (f : T ⟶ U) : Frame m T where
  Q := (QC.pull f).obj F.Q
  rk := F.rk.pull f
  x := F.x.pull f
  y := F.y.pull f

namespace Inc

variable {M N : QC U}

/-- Functor of zeros (closed subscheme in our application). -/
def zeros (a : M ⟶ N) : Subsp U where
  mem x := ∀ v, a.app x v = 0
  map {A B} φ x h := by
    have e : a.appL (U.map φ x) = 0 := by
      refine (M.isBC φ (x := x) rfl).ext fun v => ?_
      rw [mapL_apply, Hom.appL_apply, QC.Hom.naturality, h, N.map_zero']
      rfl
    exact fun v => LinearMap.congr_fun e v

/-- Quotients through which `a` factors. -/
def locus (a : M ⟶ N) : Subsp (ProjB M) where
  mem x := x.pt.kernel ≤ LinearMap.ker (a.appL x.base)
  map φ x h := by
    rw [← Grass.kernel_map_eq (x := x) (φ := φ) rfl, spanMap_le]
    intro v hv
    change a.app _ (M.map _ _ v) = 0
    rw [QC.Hom.naturality, show a.app x.base v = 0 from h hv, N.map_zero']

/-- Quotient line on PB. -/
def taut (M : QC U) : Line (ProjB M) :=
  ⟨_, Grass.hasRank_Q M 1⟩

/-- Its restriction. -/
def D (a : M ⟶ N) : Line (locus a).space :=
  (taut M).pull (locus a).ι

def proj (a : M ⟶ N) : (locus a).space ⟶ U :=
  (locus a).ι ≫ Grass.π M 1

variable (a : M ⟶ N)

def q : (QC.pull (proj a)).obj M ⟶ (D a).sheaf :=
  (QC.pull (locus a).ι).map (Grass.q M 1)

lemma surjective_q : Surjective (q a) :=
  (Grass.surjective_q M 1).pull _

/-- Factor of `a` through universal quotient on the locus. -/
def h : (D a).sheaf ⟶ (QC.pull (proj a)).obj N :=
  (surjective_q a).desc ((QC.pull (proj a)).map a) (fun _ x => by
    have e : LinearMap.ker ((q a).appL x) = x.1.pt.kernel := Grass.ker_q _
    rw [e]; exact x.2)

lemma h_q (x : (locus a).space A) (v : M.obj x.1.base) :
    (h a).app x ((q a).app x v) = a.app x.1.base v := by
  erw [h, Surjective.desc_app]; rfl

lemma h_zero (x : (locus a).space A) :
    (∀ w, (h a).app x w = 0) ↔ (zeros a).mem x.1.base := by
  refine ⟨fun H v => (h_q a x v).symm.trans (H _), fun z w => ?_⟩
  obtain ⟨v, rfl⟩ := surjective_q a x w
  exact (h_q a x v).trans (z v)

lemma of_zero {x : ProjB M A} (hx : (zeros a).mem x.base) :
    (locus a).mem x :=
  fun v _ => hx v

/-- Map to incidence from PB over a base where `a` vanishes. -/
def exc (z : T ⟶ U) (hz : ∀ {A} (x : T A), (zeros a).mem (z.app x)) :
    ProjB ((QC.pull z).obj M) ⟶ (locus a).space :=
  (locus a).lift (Grass.pullback z M 1) (fun x => of_zero a (hz x.base))

variable {P : QC U} {f : P ⟶ M}

lemma pre_iff (hf : Surjective f) (x : ProjB M A) :
    (locus (f ≫ a)).mem ((Grass.pre 1 hf).app x) ↔ (locus a).mem x := by
  change _ ≤ LinearMap.ker _ ↔ _
  rw [Grass.kernel_pre_app]
  refine ⟨fun h v hv => ?_, fun h w hw => h hw⟩
  obtain ⟨w, rfl⟩ := hf x.base v
  exact h (x := w) hv

/-- Push a graph into larger incidence. -/
def pre (hf : Surjective f) : (locus a).space ⟶ (locus (f ≫ a)).space :=
  (locus a).restrict _ (Grass.pre 1 hf) (fun hx => (pre_iff a hf _).mpr hx)

lemma zeros_comp (hf : Surjective f) (x : U A) :
    (zeros (f ≫ a)).mem x ↔ (zeros a).mem x := by
  refine ⟨fun h v => ?_, fun h w => h (f.app x w)⟩
  obtain ⟨w, rfl⟩ := hf x v
  exact h w

end Inc

namespace Frame

variable (F : Frame m U)

/-- Return section. -/
def alpha : F.y.K ⟶ F.x.X.sheaf := F.y.i ≫ F.x.p

/-- Return locus. -/
def Z : Space k := (Inc.zeros F.alpha).space
def z : F.Z ⟶ U := (Inc.zeros F.alpha).ι

/-- Graph, the blowup under regular return. -/
def G : Space k := (Inc.locus F.alpha).space
def into : F.G ⟶ ProjB F.y.K := (Inc.locus F.alpha).ι
def π : F.G ⟶ U := F.into ≫ Grass.π _ 1
def D : Line F.G := (Inc.taut _).pull F.into

/-- Exceptional divisor (in regular return), by its PB presentation. -/
abbrev E : Space k := ProjB ((QC.pull F.z).obj F.y.K)
def base : F.E ⟶ F.Z := Grass.π _ 1
def exc : F.E ⟶ F.G := Inc.exc F.alpha F.z (fun x => x.2)

lemma exc_π : F.exc ≫ F.π = F.base ≫ F.z := rfl
lemma exc_D : F.D.pull F.exc = Inc.taut _ := rfl

/-- Full incidence input Q' and extension. -/
structure Extension where
  Q : QC U
  rk : Q.HasRank (m + 1)
  i : F.y.X.sheaf ⟶ Q
  p : Q ⟶ F.y.K
  short : BShort i p

namespace Extension

variable {F} (R : F.Extension)

lemma surjective : Surjective R.p := fun _ => R.short.appSEPair.surjective

def alpha : R.Q ⟶ F.x.X.sheaf := R.p ≫ F.alpha

lemma zero (x : F.Z A) : (Inc.zeros R.alpha).mem (F.z.app x) :=
  (Inc.zeros_comp F.alpha R.surjective _).mpr x.2

/-- Full incidence. -/
def I : Space k := (Inc.locus R.alpha).space
def into : R.I ⟶ ProjB R.Q := (Inc.locus R.alpha).ι
def π : R.I ⟶ U := R.into ≫ Grass.π _ 1
def D : Line R.I := (Inc.taut _).pull R.into

/-- Vertical piece. -/
abbrev V : Space k := ProjB ((QC.pull F.z).obj R.Q)
def base : R.V ⟶ F.Z := Grass.π _ 1

def graph : F.G ⟶ R.I := Inc.pre F.alpha R.surjective
def vert : R.V ⟶ R.I := Inc.exc R.alpha F.z R.zero
def exc : F.E ⟶ R.V := Grass.pre 1 (R.surjective.pull F.z)

lemma exc_square : F.exc ≫ R.graph = R.exc ≫ R.vert := rfl
lemma graph_π : R.graph ≫ R.π = F.π := rfl
lemma vert_π : R.vert ≫ R.π = R.base ≫ F.z := rfl

def graphIso : (R.D.pull R.graph).sheaf ≅ F.D.sheaf :=
  (QC.pull F.into).mapIso (Grass.preIso 1 R.surjective)

lemma vert_D : R.D.pull R.vert = Inc.taut _ := rfl

end Extension
end Frame
end OAI.NumberTheory.Langlands.LatticeModifications.VolCross
