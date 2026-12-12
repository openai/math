module

public import OAI.NumberTheory.Transcendence.Geo.Topos.AssocCx
public import Mathlib.Algebra.Module.Pi

/-!
# Constant scalars in the sheaf formalism

AbSh.Scalar, CxSh.Scalar (analogous to Cx.Scalar): action of a ring on the
sheaf, in particular on all sections, induced by stalk actions.

As usual, provide Scalar instances only for canonical actions, and take
care with ℤ. Use `def` with implicit_reducible for noncanonical actions.
In particular if you do provide an instance over a ring of sections,
make sure its action on sections agrees definitionally with the pointwise
one in case both exist (see Sheets.HasSMul in the ModSh library).

This file also handles semilinearity and the induced Cx.Scalar actions on
sections, and Scalar for associated sheaves of complexes with ScalarF.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open CategoryTheory Opposite

variable {R : Site} {S : Site} {T : Site}
variable {K : Type*} {L : Type*} {M : Type*}

namespace Sheets

variable {A : S.pt → Type*}

/-- A constant action respects sections. -/
class HasScalar (a : Sheets A) (K : Type*) [∀ p, SMul K (A p)] : Prop where
  map (r : K) : a.Map a (fun _ => (r • ·))

lemma map_scalar [∀ p, SMul K (A p)] (a : Sheets A) [h : a.HasScalar K] (r : K) :
    a.Map a (fun _ => (r • ·)) := h.map r

variable {a : Sheets A} {D : S.pt → Type*} {d : Sheets D}

section
variable [∀ p, SMul K (A p)] [a.HasScalar K]

lemma Good.scalar {U : S.Obj} {s : S.Fam A U}
    (hs : a.Good s) (r : K) : a.Good (r • s) :=
  a.map_scalar r hs

instance (priority := low) instScalarSMulHom : SMul K (d.Hom a) where
  smul r f := ⟨r • f.app, (a.map_scalar r).comp f.map⟩

lemma Hom.scalar_app (r : K) (f : d.Hom a) :
    (r • f).app = r • f.app := rfl

end

section
variable [∀ p, AddCommGroup (A p)] [a.Additive]

instance (priority := low) instScalarModuleHom [Semiring K] [∀ p, Module K (A p)] [a.HasScalar K] :
    Module K (d.Hom a) :=
  Function.Injective.module K { toFun := Hom.app, map_zero' := rfl, map_add' := fun _ _ => rfl }
    Hom.app_injective (fun _ _ => rfl)

instance : a.HasScalar ℕ where map n _ _ h := h.nsmul n

instance : a.HasScalar ℤ where map z _ _ h := h.zsmul z

end

instance (S : Site) (X : Type*) [SMul K X] : (const S X).HasScalar K where
  map _ := map_const S _

instance (f : Geom R S) [∀ p, SMul K (A p)] [a.HasScalar K] :
    (f.pullSheets a).HasScalar K where
  map r := f.pull_map (a.map_scalar r)

end Sheets

variable [Ring K] [Ring L] [Ring M]

namespace AbSh

class Scalar (A : AbSh S) (K : Type*) [Ring K] where
  [inst (p : S.pt) : Module K (A.stalk p)]
  map (r : K) : A.sheets.Map A.sheets (fun _ => (r • ·))

attribute [implicit_reducible] Scalar.inst
attribute [instance low] Scalar.inst

variable (A : AbSh S)

instance [h : A.Scalar K] : A.sheets.HasScalar K := ⟨h.map⟩

example [A.Scalar K] : Module K A.Sections := inferInstance

@[implicit_reducible] def scalarInt : A.Scalar ℤ where
  map z := A.sheets.map_scalar z

@[implicit_reducible] def compHom [A.Scalar L] (σ : K →+* L) : A.Scalar K where
  inst _ := Module.compHom _ σ
  map r := A.sheets.map_scalar (σ r)

instance (S : Site) (X : Type*) [AddCommGroup X] [Module K X] :
    (const S X).Scalar K where
  inst _ := (inferInstance : Module K X)
  map r := (Sheets.const S X).map_scalar r

instance (f : Geom R S) [A.Scalar K] : (f.pullAb A).Scalar K where
  inst p := (inferInstance : Module K (A.stalk (f p)))
  map r := f.pull_map (A.sheets.map_scalar r)

def Hom.Semilinear {A : AbSh S} {B : AbSh S} (u : A.Hom B) (σ : K →+* L)
    [A.Scalar K] [B.Scalar L] : Prop :=
  ∀ (p : S.pt) (r : K) x, u.app p (r • x) = σ r • u.app p x

def Hom.Linear {A : AbSh S} {B : AbSh S} (u : A.Hom B) (K : Type*) [Ring K]
    [A.Scalar K] [B.Scalar K] : Prop :=
  ∀ (p : S.pt) (r : K) x, u.app p (r • x) = r • u.app p x

end AbSh

namespace CxSh

class Scalar (A : CxSh S) (K : Type*) [Ring K] where
  [scalar (p : S.pt) : (A.stalk p).Scalar K]
  map (i : ℤ) (r : K) : (A.sheets i).Map (A.sheets i) (fun _ => (r • ·))

attribute [implicit_reducible] Scalar.scalar
attribute [instance low] Scalar.scalar

section

variable (A : CxSh S)

@[implicit_reducible] def scalarInt : A.Scalar ℤ where
  scalar _ := Cx.scalarInt _
  map i z := (A.sheets i).map_scalar z

instance [h : A.Scalar K] (i : ℤ) : (A.sheets i).HasScalar K := ⟨h.map i⟩

instance [h : A.Scalar K] (i : ℤ) : (A.term i).Scalar K where
  inst p := (inferInstance : Module K ((A.stalk p).E i))
  map := h.map i

@[implicit_reducible] def compHom [A.Scalar L] (σ : K →+* L) : A.Scalar K where
  scalar _ := Cx.compHom _ σ
  map i r := (A.sheets i).map_scalar (σ r)

instance (S : Site) (X : Cx) [X.Scalar K] : (const S X).Scalar K where
  scalar _ := (inferInstance : X.Scalar K)
  map i r := (Sheets.const S (X.E i)).map_scalar r

variable [A.Scalar K]

instance (f : Geom R S) : (f.pullCx A).Scalar K where
  scalar p := (inferInstance : (A.stalk (f p)).Scalar K)
  map i r := f.pull_map ((A.sheets i).map_scalar r)

instance (U : Sh S) : (A.sectionCx U).Scalar K where
  inst i := (inferInstance : Module K (U.sheets.Hom (A.sheets i)))
  d_smul _ _ _ := Sheets.Hom.ext (funext fun _ => funext fun _ => Cx.d_smul ..)

lemma sectionEval_linear (U : Sh S) (p x) :
    (A.sectionEval U p x).Linear K := fun _ _ _ => rfl

@[simp] lemma eval_scalar (U : Sh S) (p x i) (r : K) (s) :
    (A.sectionEval U p x).f i (r • s) = r • (A.sectionEval U p x).f i s := rfl

lemma res_linear {U : Sh S} {V : Sh S} (i : V.Hom U) : (A.res i).Linear K :=
  fun _ _ _ => rfl

instance : Cx.ScalarF K A.presheaf where
  scalar U := (inferInstance : (A.sectionCx (S.yon U.unop)).Scalar K)
  linear g := A.res_linear (S.yonMap g.unop)

instance (f : Geom S T) : Cx.ScalarF K (f.pushPre A) where
  scalar U := (inferInstance : (A.sectionCx (f.overSh U.unop)).Scalar K)
  linear g := A.res_linear (f.overHom g.unop)

def smulMap (r : K) : A.Hom A where
  app _ := Cx.smulMap _ r
  map i := (A.sheets i).map_scalar r

end

namespace Arrow

variable {A : CxSh T} {B : CxSh S} {C : CxSh R}

def Semilinear (u : A.Arrow B) (σ : K →+* L)
    [A.Scalar K] [B.Scalar L] : Prop :=
  ∀ p, (u.app p).Semilinear σ

def Linear (u : A.Arrow B) (K : Type*) [Ring K]
    [A.Scalar K] [B.Scalar K] : Prop :=
  ∀ p, (u.app p).Linear K

variable {u : A.Arrow B} {v : B.Arrow C}
variable {U : Sh T} {V : Sh S}

section
variable [A.Scalar K] [B.Scalar L] {σ : K →+* L}

lemma Semilinear.onSection (h : u.Semilinear σ) (k : Sh.Piece u.base U V) :
    (u.onSection k).Semilinear σ :=
  fun _ _ _ => section_ext fun p _ => h p _ _ _

lemma Semilinear.presheaf (h : u.Semilinear σ) : u.presheaf.Semilinear σ :=
  fun _ => h.onSection _

lemma Semilinear.comp [C.Scalar M] {τ : L →+* M} {ρ : K →+* M}
    [RingHomCompTriple σ τ ρ] (hv : v.Semilinear τ) (hu : u.Semilinear σ) :
    (v.comp u).Semilinear ρ :=
  fun p => (hv p).comp (hu (v.base p))

end

section
variable [A.Scalar K] [B.Scalar K]

lemma Linear.semi (h : u.Linear K) : u.Semilinear (RingHom.id K) := h

lemma Linear.onSection (h : u.Linear K) (k : Sh.Piece u.base U V) :
    (u.onSection k).Linear K := h.semi.onSection k

lemma Linear.presheaf (h : u.Linear K) : u.presheaf.Linear K := h.semi.presheaf

lemma Linear.comp [C.Scalar K] (hv : v.Linear K) (hu : u.Linear K) :
    (v.comp u).Linear K := hv.semi.comp hu.semi

@[simp] lemma linear_id : (id A).Linear K := fun _ => Cx.Hom.linear_id

end

attribute [local instance] scalarInt
lemma linear_int (u : A.Arrow B) : u.Linear ℤ := fun p => (u.app p).linear_int

end Arrow

namespace Hom

variable {A : CxSh S} {B : CxSh S} {C : CxSh S}

def Semilinear (u : A.Hom B) (σ : K →+* L)
    [A.Scalar K] [B.Scalar L] : Prop :=
  ∀ p, (u.app p).Semilinear σ

def Linear (u : A.Hom B) (K : Type*) [Ring K]
    [A.Scalar K] [B.Scalar K] : Prop :=
  ∀ p, (u.app p).Linear K

variable {u w : A.Hom B} {v : B.Hom C}

section
variable [A.Scalar K] [B.Scalar L] {σ : K →+* L}

lemma Semilinear.arrow (h : u.Semilinear σ) : u.arrow.Semilinear σ := h

lemma Semilinear.onSection (h : u.Semilinear σ) (U : Sh S) :
    (u.onSection U).Semilinear σ :=
  h.arrow.onSection _

lemma Semilinear.presheaf (h : u.Semilinear σ) : u.presheaf.Semilinear σ :=
  fun _ => h.onSection _

lemma Semilinear.comp [C.Scalar M] {τ : L →+* M} {ρ : K →+* M}
    [RingHomCompTriple σ τ ρ] (hv : v.Semilinear τ) (hu : u.Semilinear σ) :
    (v.comp u).Semilinear ρ := fun p => (hv p).comp (hu p)

lemma Semilinear.add (hu : u.Semilinear σ) (hw : w.Semilinear σ) : (u+w).Semilinear σ :=
  fun p => (hu p).add (hw p)

lemma Semilinear.neg (hu : u.Semilinear σ) : (-u).Semilinear σ :=
  fun p => (hu p).neg

@[simp] lemma semilinear_zero : (0 : A.Hom B).Semilinear σ := fun _ => Cx.Hom.semilinear_zero

end

section
variable [A.Scalar K] [B.Scalar K]

lemma Linear.semi (h : u.Linear K) : u.Semilinear (RingHom.id K) := h

lemma Linear.arrow (h : u.Linear K) : u.arrow.Linear K := h

lemma Linear.onSection (h : u.Linear K) (U : Sh S) :
    (u.onSection U).Linear K := h.semi.onSection U

lemma Linear.presheaf (h : u.Linear K) : u.presheaf.Linear K := h.semi.presheaf

lemma Linear.comp [C.Scalar K] (hv : v.Linear K) (hu : u.Linear K) :
    (v.comp u).Linear K := hv.semi.comp hu.semi

@[simp] lemma linear_id : (id A).Linear K := fun _ => Cx.Hom.linear_id

lemma Linear.add (hu : u.Linear K) (hw : w.Linear K) : (u+w).Linear K :=
  hu.semi.add hw.semi

lemma Linear.neg (hu : u.Linear K) : (-u).Linear K := hu.semi.neg

@[simp] lemma linear_zero : (0 : A.Hom B).Linear K := fun _ => Cx.Hom.linear_zero

end

attribute [local instance] scalarInt
lemma linear_int (u : A.Hom B) : u.Linear ℤ := fun p => (u.app p).linear_int

end Hom

end CxSh


namespace Site

variable (S) (N : S.Objᵒᵖ ⥤ AddCommGrpCat)
variable [∀ U, Module K (N.obj U)]

section
variable (h : ∀ ⦃U V⦄ (i : U ⟶ V) (r : K) x,
  N.map i (r • x) = r • N.map i x)

@[implicit_reducible]
def abAct (p : S.pt) (r : K) : S.AbStalk N p → S.AbStalk N p :=
  S.germLift (N ⋙ forget _)
    (fun U x (s : N.obj (op U)) => S.germ₀ N x (r • s))
    (by
      intro U V i y s
      change S.abGerm N y (r • N.map i.op s) = _
      rw [← h, abGerm_map]
      rfl)

lemma abAct_germ {U : S.Obj} {p : S.pt} (x : S.ptOver U p) (r : K) (s) :
    S.abAct N h p r (S.abGerm N x s) = S.abGerm N x (r • s) := rfl

@[implicit_reducible]
def abModule (p : S.pt) : Module K (S.AbStalk N p) where
  smul := S.abAct N h p
  one_smul t := by
    obtain ⟨U,x,s,rfl⟩ := S.abGerm_surj N t
    change S.abAct N h p _ _ = _
    rw [abAct_germ, one_smul]
  mul_smul a b t := by
    obtain ⟨U,x,s,rfl⟩ := S.abGerm_surj N t
    change S.abGerm N x ((a*b) • s) = S.abGerm N x (a • b • s)
    rw [mul_smul]
  smul_zero r := by
    obtain ⟨U,⟨x⟩⟩ := S.inhabited p
    change S.abAct N h p _ _ = _
    rw [← map_zero (S.abGerm N x), abAct_germ, smul_zero]
  smul_add r a b := by
    obtain ⟨U,x,s,t,rfl,rfl⟩ :
        ∃ (U : S.Obj) (x : S.ptOver U p) (s t : N.obj (op U)),
          S.abGerm N x s = a ∧ S.abGerm N x t = b :=
      S.germ_surj₂ (N ⋙ forget _) (N ⋙ forget _) a b
    rw [← map_add]
    change S.abGerm N x (r • (s+t)) = S.abGerm N x (r • s) + S.abGerm N x (r • t)
    rw [smul_add, map_add]
  add_smul a b t := by
    obtain ⟨U,x,s,rfl⟩ := S.abGerm_surj N t
    change S.abGerm N x ((a+b) • s) = S.abGerm N x (a • s) + S.abGerm N x (b • s)
    rw [add_smul, map_add]
  zero_smul t := by
    obtain ⟨U,x,s,rfl⟩ := S.abGerm_surj N t
    change S.abGerm N x ((0 : K) • s) = 0
    rw [zero_smul, map_zero]

@[implicit_reducible]
def assocAbScalar : (S.assocAb N).Scalar K where
  inst := S.abModule N h
  map r := S.assoc_map (N ⋙ forget _)
    (fun U (s : N.obj (op U)) => S.abGerm_good N (r • s))

end

variable (P : S.Objᵒᵖ ⥤ Cx) [Cx.ScalarF K P]

@[implicit_reducible]
def assocTermScalar (i : ℤ) : (S.assocTerm P i).Scalar K :=
  letI : ∀ U, Module K ((Cx.familyAt P i).obj U) :=
    fun U => (inferInstance : Module K ((P.obj U).E i))
  S.assocAbScalar (Cx.familyAt P i)
    (fun _ _ g => Cx.linear_map P g i)

instance assocCxScalar : (S.assocCx P).Scalar K where
  scalar p := {
    inst i := (S.assocTermScalar P i).inst p
    d_smul {i j} h r t := by
      obtain ⟨U,x,s,rfl⟩ := S.cxGerm_surj P i t
      change (S.cxGerm P x).f j ((P.obj (op U)).d h (r • s)) =
        (S.cxGerm P x).f j (r • (P.obj (op U)).d h s)
      rw [Cx.d_smul] }
  map i r := (S.assocTermScalar P i).map r

lemma cxGerm_linear {U : S.Obj} {p : S.pt} (x : S.ptOver U p) :
    (S.cxGerm P x).Linear K := fun _ _ _ => rfl

lemma assocUnit_linear : (S.assocUnit P).Linear K :=
  fun _ _ _ _ => CxSh.section_ext fun _ _ => rfl

variable {σ : K →+* L}

lemma liftArrow_semilinear {R : Site} (f : Geom R S) {B : CxSh R} [B.Scalar L]
    {k : Cx.NatX P (f.pushPre B)} (h : k.Semilinear σ) :
    (S.liftArrow P f k).Semilinear σ := by
  intro p i r t
  change ((S.liftArrow P f k).app p).f i (r • (t : ((S.assocCx P).stalk (f p)).E i)) = _
  obtain ⟨U,x,s,rfl⟩ := S.cxGerm_surj P i t
  change (B.sectionEval (f.overSh U) p x).f i ((k.app (op U)).f i (r • s)) = _
  rw [h]
  rfl

lemma liftHom_semilinear {B : CxSh S} [B.Scalar L]
    {k : Cx.NatX P B.presheaf} (h : k.Semilinear σ) :
    (S.liftHom P k).Semilinear σ :=
  S.liftArrow_semilinear P (.id S) (B := B) h

lemma assocMap_semilinear {Q : S.Objᵒᵖ ⥤ Cx} [Cx.ScalarF L Q]
    {k : Cx.NatX P Q} (h : k.Semilinear σ) :
    (S.assocMap P k).Semilinear σ :=
  S.liftHom_semilinear P (fun U => (S.assocUnit_linear Q U).semi.comp (h U))

lemma liftArrow_linear {R : Site} (f : Geom R S) {B : CxSh R} [B.Scalar K]
    {k : Cx.NatX P (f.pushPre B)} (h : k.Linear K) :
    (S.liftArrow P f k).Linear K :=
  S.liftArrow_semilinear P f (σ := RingHom.id K) h

lemma liftHom_linear {B : CxSh S} [B.Scalar K]
    {k : Cx.NatX P B.presheaf} (h : k.Linear K) :
    (S.liftHom P k).Linear K :=
  S.liftHom_semilinear P (σ := RingHom.id K) h

lemma assocMap_linear {Q : S.Objᵒᵖ ⥤ Cx} [Cx.ScalarF K Q]
    {k : Cx.NatX P Q} (h : k.Linear K) :
    (S.assocMap P k).Linear K :=
  S.assocMap_semilinear P (σ := RingHom.id K) h

end Site

end OAI.NumberTheory.Transcendence
