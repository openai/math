module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.IVHSReduction
public import OAI.NumberTheory.Transcendence.MumfordTate.H.IVHSLineData
public import OAI.NumberTheory.Transcendence.MumfordTate.H.IVHSRoof
public import OAI.NumberTheory.Transcendence.Geo.Katz.HConn

/-!
# Katz connection on a line

We supply the differential input of the reduction. Define the connection
through the one-term diagram, and use the regularity of dt. Transfer to
the single-scheme jet roof. Filtered transversality follows, and the
lifting criterion of the filtered roof can be applied.

We set up the one-term-diagram wrappers also for later comparison to the
disk. `Conn.conn` is the transport of `katz` along `Conn.eval`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.IVHS

open AlgebraicGeometry CategoryTheory

namespace Conn

open LogFam LogSch Function

section Vertex

variable {J : Type*} [Category* J]

def vertex (F : Jᵒᵖ ⥤ Cx.{0}) (i : J) (n : ℤ) :
    ((Cell.single i).coh F).H n ≃+ (F.obj (.op i)).H n :=
  Cx.isoHEquiv (Cell.cohSingleIso F i) n

def conj (F : Jᵒᵖ ⥤ Cx.{0}) (i : J) (n : ℤ)
    (d : AddMonoid.End (((Cell.single i).coh F).H n)) :
    AddMonoid.End ((F.obj (.op i)).H n) :=
  (vertex F i n).toAddMonoidHom.comp (d.comp (vertex F i n).symm.toAddMonoidHom)

lemma conj_vertex (F : Jᵒᵖ ⥤ Cx.{0}) (i : J) (n : ℤ) (d x) :
    conj F i n d (vertex F i n x) = vertex F i n (d x) := by
  change vertex F i n (d ((vertex F i n).symm (vertex F i n x))) = _
  rw [AddEquiv.symm_apply_apply]

variable {F G : Jᵒᵖ ⥤ Cx.{0}}

lemma vertex_nat (f : Cx.NatX F G) (i : J) (n : ℤ) (x) :
    vertex G i n (((Cell.single i).cohNat f).H n x) =
      (f.app (.op i)).H n (vertex F i n x) :=
  Cx.square_H_apply (Cell.cohSingleIso_nat _ f i) x

lemma conj_eq (p q : Cx.NatX F G) (i : J) (n : ℤ) (d)
    (h : ∀ x, d (((Cell.single i).cohNat p).H n x) = ((Cell.single i).cohNat q).H n x)
    (x) :
    conj G i n d ((p.app (.op i)).H n x) = (q.app (.op i)).H n x := by
  obtain ⟨x, rfl⟩ := (vertex F i n).surjective x
  rw [← vertex_nat, ← vertex_nat, conj_vertex, h]

attribute [local irreducible] CxSh.Arrow.rg CxSh.Hom.rg CxSh.sectionCx CxSh.god

lemma graphCoeffs {S : Sites.{0} J} {A B : CDGACoeffs.{0, 0} S} {D : A.JetData B}
    (r : D.Regular) (i : J) (n : ℤ) :
    Roof.Graph (r.good i) (n := n)
      (conj B.cx.Rsections i n (D.conn (Cell.single i) n)) where
  regular := r i
  eq := conj_eq r.good.p.rg r.good.q.rg i n _ (CDGACoeffs.JetData.conn_p r)

end Vertex

abbrev Shape := Discrete Unit
abbrev pt : Shape := Discrete.mk ()
abbrev W := Cell.single pt

variable {K : Type} [CommRing K]

abbrev diag (X : SchFT K) : Shape ⥤ SchFT K :=
  (Functor.const Shape).obj X

abbrev diagram (X : SchFT K) :=
  diag X ⋙ LogFam.ofSFT (Sp K)

lemma tr {P : Param} {X : SchFT P.R} (sm : Smooth X.π) :
    Transverse (diagram X) P.proj P.dt :=
  P.transverse (diag X) (fun _ => sm)

scoped instance scalar (X : SchFT K) : Cx.ScalarF K (DR (diagram X)) :=
  drScalar (diagram X) (spScalars K)

section
attribute [local irreducible] DiffSpace.derived LogFam.space LogFam.Map.space LogFam.spaceScalar
attribute [local irreducible] katz

/-- Evaluation at the single vertex for the one-term diagram. -/
def eval (X : SchFT K) (n : ℤ) :
    hcell (diagram X) W n ≃ₗ[K] Full X n :=
  { vertex (DR (diagram X)) pt n with
    map_smul' := (Cell.cohSingleIso_linear (DR (diagram X)) K pt).H_smul }

variable (P : Param) (X : SchFT P.R)

/-- Katz connection on the family. -/
def conn : Op P X :=
  fun n =>
    (eval X n).toAddEquiv.toAddMonoidHom.comp
      ((katz (diagram X) P.proj P.dt W n).comp (eval X n).symm.toAddEquiv.toAddMonoidHom)

lemma eval_katz (n x) :
    eval X n (katz (diagram X) P.proj P.dt W n x) = conn P X n (eval X n x) :=
  by
    change _ = eval X n (katz (diagram X) P.proj P.dt W n ((eval X n).symm (eval X n x)))
    rw [LinearEquiv.symm_apply_apply]

attribute [local irreducible] eval conn

lemma leibniz (sm : Smooth X.π) (n : ℤ) :
    Leibniz P (conn P X n) := by
  have h {a b} (ha : HasDeriv P.proj P.dt (spScalars P.R a) (spScalars P.R b))
      (x : Full X n) :
      conn P X n (a • x) = a • conn P X n x + b • x := by
    obtain ⟨x, rfl⟩ := (eval X n).surjective x
    rw [← map_smul, ← eval_katz, ← eval_katz]
    rw [(tr sm).katz_smul ha, map_add, map_smul, map_smul]
  constructor
  · intro a x
    rw [h (P.hasDeriv_const a), zero_smul, add_zero]
  · intro x
    rw [h P.hasDeriv_t, one_smul]

end

attribute [local irreducible] CxSh.god CxSh.sectionCx CxSh.Arrow.rg CxSh.Hom.rg

variable {P : Param} {X : SchFT P.R}

lemma graph (sm : Smooth X.π) (n : ℤ) :
    Roof.Graph ((tr sm).regular.good pt) (n := n) (conn P X n) :=
  graphCoeffs (tr sm).regular pt n

private lemma graph_derived {B : DiffSpace} {A : DiffSh B.pl.log}
    {D : A.cdga.JetData B.cdga} {g : D.Good} {n : ℤ}
    {d : (DiffSpace.derived.obj B).H n → (DiffSpace.derived.obj B).H n}
    (h : Roof.Graph g d) (p : ℤ) (x : ((DiffSpace.derivedF p).obj B).H n) :
    d (((DiffSpace.incF p).obj B).H n x) ∈ Set.range (((DiffSpace.incF (p-1)).obj B).H n) :=
  h.transverse p x

section

attribute [local irreducible] DiffSpace.derived DiffSpace.derivedF DiffSpace.incF

set_option maxHeartbeats 1000000 in
lemma transverse (sm : Smooth X.π) (p n : ℤ) :
    Set.MapsTo (conn P X n) (imageF p X n) (imageF (p-1) X n) := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := graph_derived (B := (lg X).space) (A := (lg X).absDiff P.proj)
    (d := conn P X n) (graph sm n) p x
  exact ⟨y, (M.map_apply _ _ _ _).trans (hy.trans (congrArg _ (M.map_apply _ _ _ _).symm))⟩

end

/-! ## Restriction to fibers

We work at the level of differential spaces to apply the lifting
criterion. `A` corresponds to absolute forms on the total space of
the family; `B`, relative; `C`, forms on a fiber. `t` is the parameter.
-/

section Restriction
open DiffSpace

variable {B C : DiffSpace} {A : DiffSh B.pl.log}
  {D : A.cdga.JetData B.cdga} (g : D.Good)

def times (s : B.Scalar K) (t : K) (p : ℤ) :
    (Roof.F B.cdga.cx p).Hom (Roof.F B.cdga.cx p) :=
  letI := s.constMap.scalar
  (Roof.F B.cdga.cx p).smulMap t

lemma incl_smul
    (π : A.Allows B.diff (.id _)) (hπ : ∀ x, (D.stalk x).π = (π x).map)
    (x : B.site.pt) {p q : ℤ} (h : p + 1 = q)
    (s : B.Scalar K) (t : K) (y) :
    (g x).incl h ((((times s t p).app x).f p) y).1 =
      (s.val t x () • ((g x).incl h y.1 : (A.piece q).stalk x)) := by
  have he := (g x).incl_smul h ((A.stalk x).base (s.val t x ())) y.1
  erw [hπ, (π x).map_base] at he
  exact he

lemma compAllows (π : A.Allows B.diff (.id _)) (f : C ⟶ B) :
    A.Allows C.diff f.arrow.toMap.log :=
  f.allows.comp π

def restricts (π : A.Allows B.diff (.id _))
    (hπ : ∀ x, (D.stalk x).π = (π x).map)
    (s : B.Scalar K) (t : K) (f : C ⟶ B)
    (zero : f.arrow.toMap.ring.sections (s.val t) = 0)
    (p : ℤ) :
    Roof.Restricts g p (times s t (p-1)) f.forms.cx
      ((compAllows π f).pieceMap p).fromPull.ab where
  k := (f.arrow.toMap.ring.unitMod (A.piece p)).ab
  comm a x := by
    rw [hπ]
    refine (((compAllows π f).pieceMap p).fromPull_unitMod a x).trans ?_
    exact congrArg (fun h => h.component p x) ((f.allows a).map_comp (π _))
  kills a y := by
    rw [incl_smul g π hπ]
    refine (LinearMap.map_smulₛₗ
      ((f.arrow.toMap.ring.unitMod (A.piece p)).stalk a) _ _).trans ?_
    have he : f.arrow.toMap.ring.stalk a (s.val t _ ()) = 0 :=
      congrArg (fun z => z a ()) zero
    erw [he, zero_smul]

lemma times_rg (s : B.Scalar K) (t : K) (p : ℤ) :
    letI := (derivedF p).scalar s
    (times s t p).rg = ((derivedF p).obj B).smulMap t :=
  letI := s.constMap.scalar
  (Roof.F B.cdga.cx p).rg_smulMap t

/-- Conditions for lifting, at cohomology level. This interface
permits crossing to/from the underlying Godement complexes. -/
structure Conditions {X Y : Cx.{0}} (f : X ⟶ₖ Y)
    {U V : ℤ → Cx.{0}} (F : ∀ p, U p ⟶ₖ V p)
    (i : ∀ p, U p ⟶ₖ X) (j : ∀ p, V p ⟶ₖ Y)
    (m : ∀ p, U p ⟶ₖ U p)
    (n : ℤ) (d : X.H n → X.H n) : Prop where
  strict (p n') : Injective ((j p).H n')
  surj (p) : Surjective ((F p).H n)
  ker (p x) : (F p).H n x = 0 → x ∈ Set.range ((m p).H n)
  vanish (p x) : f.H n (d ((i p).H n x)) ∈ Set.range ((j p).H n)

def Cond (s : B.Scalar K) (t : K) (f : C ⟶ B) (n : ℤ)
    (d : (derived.obj B).H n → (derived.obj B).H n) : Prop :=
  Conditions (derived.map f) (fun p => (derivedF p).map f)
    (fun p => (incF p).obj B) (fun p => (incF p).obj C)
    (fun p => letI := (derivedF p).scalar s; ((derivedF p).obj B).smulMap t)
    n d

attribute [local irreducible] AbSh.Hom.H

lemma lifts (π : A.Allows B.diff (.id _))
    (hπ : ∀ x, (D.stalk x).π = (π x).map)
    (s : B.Scalar K) (t : K) (f : C ⟶ B)
    (zero : f.arrow.toMap.ring.sections (s.val t) = 0)
    (n : ℤ) (d : (derived.obj B).H n → (derived.obj B).H n)
    (h : Roof.Graph g (n := n) d)
    (c : Cond s t f n d)
    (p : ℤ) :
    Surjective (((compAllows π f).pieceMap p).fromPull.ab.H (n-p)) := by
  have e : Conditions f.forms.cx.rg (fun q => (Roof.cutMap f.forms.cx q).rg)
        (fun q => (B.cdga.cx.cut q).ι.rg) (fun q => (C.cdga.cx.cut q).ι.rg)
        (fun q => (times s t q).rg) n d := by
    rw [funext (times_rg s t)]
    exact c
  exact Roof.criterion (restricts g π hπ s t f zero p)
    h e.strict (e.surj p) (e.ker (p-1)) (e.vanish p)

end Restriction

/-! ### The central fiber -/

/-- Identify the absolute forms in the connection construction with
the absolute forms used for our lifting condition. -/
lemma abs_eq :
    (lg X).absDiff P.proj = (lg (X.post P.abs)).diff :=
  congrArg (fun u : (lg X).total ⟶ units (Sp ℂ) => DiffSh.rel u.log) (unitsMap_comp X.π P.abs).symm

variable {Y : SchFT ℂ} (c : FiberMap P.good_zero Y X)

lemma rel : ((lg X).absDiff P.proj).Allows (lg X).diff (.id _) := (lg X).allows_rel P.proj

lemma zero :
    (lgMap c).space.arrow.toMap.ring.sections (((lg X).spaceScalar (spScalars P.R)).val P.t) = 0 := by
  refine ((lgMap c).spaceScalar_maps _ (unitsMap_mapSec _) P.t).trans ?_
  rw [P.ev_t, map_zero]

def LiftFrom (n : ℤ) (A : DiffSh (lg X).total.log) : Prop :=
  ∃ h : A.Allows (lg Y).diff (lgMap c).hom.log,
    ∀ p, Surjective ((h.pieceMap p).fromPull.ab.H (n-p))

lemma of_lift {n : ℤ} (h : LiftFrom c n ((lg X).absDiff P.proj)) :
    LiftsForms n (Param.incl c) := by
  rw [abs_eq] at h
  obtain ⟨_, h⟩ := h
  exact h

abbrev s (P : Param) (X : SchFT P.R) := (lg X).spaceScalar (spScalars P.R)

attribute [local irreducible] AbSh.Hom.H

lemma lifts_forms (sm : Smooth X.π) (n : ℤ)
    (h : Cond (s P X) P.t (lgMap c).space n (conn P X n)) :
    LiftsForms n (Param.incl c) :=
  of_lift c ⟨compAllows rel (lgMap c).space,
    lifts ((tr sm).regular.good pt) rel (fun _ => rfl)
      (s P X) P.t (lgMap c).space (zero c) n (conn P X n)
      (graph sm n) h⟩

attribute [local irreducible] DiffSpace.derived DiffSpace.derivedF DiffSpace.incF
attribute [local irreducible] LogFam.space LogFam.Map.space LogFam.spaceScalar conn

theorem differential (sm : Smooth X.π) : Differential (conn P X) where
  leibniz := leibniz P X sm
  transverse := transverse sm
  lifts c' strict n surj ker vanish :=
    lifts_forms c' sm n ⟨strict, surj, ker,
      fun p x => vanish p _ ⟨x, rfl⟩⟩

end Conn
end OAI.NumberTheory.Transcendence.MumfordTate.H.IVHS
